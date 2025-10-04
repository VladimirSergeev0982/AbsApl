module Interpreter

type name = string

type expression =
    | Abstraction of name * expression * expression
    | Application of expression * expression
    | FromContext of name
    | Function of expression * int * list<string> * Map<name, expression>
    | BuiltIn of name * bool * int * list<expression>
    | Int_ of int
    | Float_ of float
    | Bool_ of bool
    | NIL_

type context = Map<name, expression>

let rec eval (e: expression) (ctx: context) =
    match e with
    | Abstraction(n, e1, e2) -> let _e1 = eval e1 ctx in eval e2 (Map.add n _e1 ctx)
    | Application(e, arg: expression) -> apply (eval e ctx) arg ctx
    | FromContext n -> eval (Map.find n ctx) ctx
    | Function(_, _, _, _) -> e
    | BuiltIn(_, _, _, _) -> e
    | Int_ _ -> e
    | Float_ _ -> e
    | Bool_ _ -> e
    | NIL_ -> e

and apply (f: expression) (arg: expression) (c: context) =
    match f with
    | Function(expr, argC, argNs, argVs) ->
        let _argC = argC - 1

        let _argVs = Map.add argNs.[_argC] (eval arg c) argVs

        if _argC > 0 then
            Function(expr, _argC, argNs, _argVs)
        else
            let _c = Map.fold (fun acc k v -> Map.add k v acc) c _argVs
            eval expr _c

    | BuiltIn(n, isLazy, argC, argVs) ->
        let _argC = argC - 1

        let _argVs = List.append argVs [ if isLazy then arg else eval arg c ]

        if _argC > 0 then
            BuiltIn(n, isLazy, _argC, _argVs)
        else
            getBuiltIn n c _argVs

    | _ -> failwith "Application failed"

and getBuiltIn (n: name) (ctx: context) =
    match n with
    | "Not" ->
        fun (args: list<expression>) ->
            match args.[0] with
            | Bool_ a -> Bool_(a = false)
            | _ -> failwith "Incompatible type (Not)"

    | "And" ->
        fun (args: list<expression>) ->
            match args.[0], args.[1] with
            | Bool_ a, Bool_ b -> Bool_(a && b)
            | _ -> failwith "Incompatible types (And)"

    | "Or" ->
        fun (args: list<expression>) ->
            match args.[0], args.[1] with
            | Bool_ a, Bool_ b -> Bool_(a || b)
            | _ -> failwith "Incompatible types (Or)"

    | "Equal" ->
        fun (args: list<expression>) ->
            match args.[0], args.[1] with
            | Bool_ a, Bool_ b -> Bool_(a = b)
            | Int_ a, Int_ b -> Bool_(a = b)
            | Float_ a, Float_ b -> Bool_(a = b)
            | _ -> failwith "Incompatible types (Equal)"

    | "NotEqual" ->
        fun (args: list<expression>) ->
            match args.[0], args.[1] with
            | Bool_ a, Bool_ b -> Bool_(a = b = false)
            | Int_ a, Int_ b -> Bool_(a = b = false)
            | Float_ a, Float_ b -> Bool_(a = b = false)
            | _ -> failwith "Incompatible types (NotEqual)"

    | "Greater" ->
        fun (args: list<expression>) ->
            match args.[0], args.[1] with
            | Int_ a, Int_ b -> Bool_(a > b)
            | Float_ a, Float_ b -> Bool_(a > b)
            | _ -> failwith "Incompatible types (Greater)"

    | "Less" ->
        fun (args: list<expression>) ->
            match args.[0], args.[1] with
            | Int_ a, Int_ b -> Bool_(a < b)
            | Float_ a, Float_ b -> Bool_(a < b)
            | _ -> failwith "Incompatible types (Less)"

    | "Plus" ->
        fun (args: list<expression>) ->
            match args.[0], args.[1] with
            | Int_ a, Int_ b -> Int_(a + b)
            | Float_ a, Float_ b -> Float_(a + b)
            | _ -> failwith "Incompatible types (Plus)"

    | "Minus" ->
        fun (args: list<expression>) ->
            match args.[0], args.[1] with
            | Int_ a, Int_ b -> Int_(a - b)
            | Float_ a, Float_ b -> Float_(a - b)
            | _ -> failwith "Incompatible types (Minus)"

    | "Divide" ->
        fun (args: list<expression>) ->
            match args.[0], args.[1] with
            | Int_ a, Int_ b -> Int_(a / b)
            | Float_ a, Float_ b -> Float_(a / b)
            | _ -> failwith "Incompatible types (Divide)"

    | "Multiply" ->
        fun (args: list<expression>) ->
            match args.[0], args.[1] with
            | Int_ a, Int_ b -> Int_(a * b)
            | Float_ a, Float_ b -> Float_(a * b)
            | _ -> failwith "Incompatible types (Multiply)"

    | "Cond" ->
        fun (args: list<expression>) ->
            let arg0 =
                match args.[2] with
                | FromContext v -> eval args.[2] ctx
                | _ -> args.[2]

            let arg1 =
                match args.[1] with
                | FromContext v -> eval args.[1] ctx
                | _ -> args.[1]

            let arg2 =
                match args.[0] with
                | FromContext v -> eval args.[0] ctx
                | _ -> args.[0]

            match eval arg0 ctx with
            | Bool_ v when v -> eval arg1 ctx
            | Bool_ v when v = false -> eval arg2 ctx
            | _ -> failwith "Incompatible types (Cond)"

    | "Cycle" ->
        fun (args: list<expression>) ->
            let arg0 =
                match args.[2] with
                | FromContext v -> eval args.[2] ctx
                | _ -> args.[2]

            let arg1 =
                match args.[1] with
                | FromContext v -> eval args.[1] ctx
                | _ -> args.[1]

            let arg2 =
                match args.[0] with
                | FromContext v -> eval args.[0] ctx
                | _ -> args.[0]

            match arg0, arg1 with
            | Function(_, _, _, _), Function(_, _, _, _) -> cycle arg0 arg1 arg2 ctx
            | _ -> failwith "Incompatible types (Cycle)"

    | _ -> failwith "Unknown built-in function"

and cycle (head: expression) (body: expression) (state: expression) (ctx: context) =
    match apply head state ctx with
    | Bool_ v when v -> cycle head body (apply body state ctx) ctx
    | Bool_ v when v = false -> state
    | _ -> failwith "Cycle failed"

let runExpr (expr: expression) = eval expr Map.empty

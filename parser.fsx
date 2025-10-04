#r "nuget: FParsec"
#load "Interpreter.fsx"

open System
open FParsec
open Interpreter

type lexeme =
    | Decimal of int
    | Real of float
    | KeyWord of string
    | ObjectName of string

type lexemeList =
    | Nil
    | Lexeme of lexeme
    | Cons of lexemeList * lexemeList

let emptyLexemeList: lexemeList = Nil

let rec reverse (l: lexemeList) (acc: lexemeList) =
    match l with
    | Nil -> acc
    | Lexeme _ -> Cons(l, acc)
    | Cons(head, tail) -> reverse tail (Cons(head, acc))

let rec getNames (args: lexemeList) (acc: List<name>) =
    match args with
    | Nil -> acc
    | Cons(Lexeme(ObjectName n), tail) -> getNames tail (List.append acc [ n ])
    | _ -> failwith "Failed to get object name"

let rec buildAbsTree (args: lexemeList) (expr: lexemeList) : expression =
    let argNs = getNames args List.Empty

    Function(buildExpressionTree expr, List.length argNs, argNs, Map.empty)

and buildAplTree (obj: expression) (args: lexemeList) : expression =
    let _args = List.rev (buildET args List.Empty)

    let rec buildAT (_obj: expression) (eArgs: List<expression>) : expression =
        match eArgs with
        | [] -> _obj
        | head :: tail -> buildAT (Application(_obj, head)) tail

    buildAT obj _args

and buildET (l: lexemeList) (acc: list<expression>) : list<expression> =
    match l with
    | Nil -> acc

    | Cons(Lexeme(KeyWord "NIL"), tail) -> buildET tail (List.append acc [ NIL_ ])

    | Cons(Lexeme(KeyWord "TRUE"), tail) -> buildET tail (List.append acc [ Bool_ true ])

    | Cons(Lexeme(KeyWord "FALSE"), tail) -> buildET tail (List.append acc [ Bool_ false ])

    | Cons(Lexeme(KeyWord "def"), Cons(objName, Cons(args, Cons(Lexeme(KeyWord "="), Cons(expr, tail))))) ->
        match objName with
        | Lexeme(ObjectName n) ->
            match args with
            | Cons(_, _) -> [ Abstraction(n, buildAbsTree args expr, buildExpressionTree tail) ]
            | _ -> failwith "def: Cannot find arguments"
        | _ -> failwith "def: Not a function name"

    | Cons(Lexeme(KeyWord "def"), Cons(objName, Cons(Lexeme(KeyWord "="), Cons(expr, tail)))) ->
        match objName with
        | Lexeme(ObjectName n) -> [ Abstraction(n, buildExpressionTree expr, buildExpressionTree tail) ]
        | _ -> failwith "def: Not a variable name"

    | Cons(Lexeme(KeyWord "Cond"), Cons(args, tail)) ->
        buildET tail (List.append acc [ buildAplTree (BuiltIn("Cond", true, 3, [])) args ])

    | Cons(Lexeme(KeyWord "Cycle"), Cons(args, tail)) ->
        buildET tail (List.append acc [ buildAplTree (BuiltIn("Cycle", true, 3, [])) args ])

    | Cons(Lexeme(KeyWord "!"), Cons(right, tail)) ->
        buildET
            tail
            (List.append acc [ Application(BuiltIn("Not", false, 1, []), buildExpressionTree (Cons(right, Nil))) ])

    | Cons(Lexeme(KeyWord "and"), Cons(right, tail)) ->
        buildET
            tail
            (List.append
                (List.take (List.length acc - 1) acc)
                [ Application(
                      Application(BuiltIn("And", false, 2, []), List.last acc),
                      buildExpressionTree (Cons(right, Nil))
                  ) ])

    | Cons(Lexeme(KeyWord "or"), Cons(right, tail)) ->
        buildET
            tail
            (List.append
                (List.take (List.length acc - 1) acc)
                [ Application(
                      Application(BuiltIn("Or", false, 2, []), List.last acc),
                      buildExpressionTree (Cons(right, Nil))
                  ) ])

    | Cons(Lexeme(KeyWord "=="), Cons(right, tail)) ->
        buildET
            tail
            (List.append
                (List.take (List.length acc - 1) acc)
                [ Application(
                      Application(BuiltIn("Equal", false, 2, []), List.last acc),
                      buildExpressionTree (Cons(right, Nil))
                  ) ])

    | Cons(Lexeme(KeyWord "!="), Cons(right, tail)) ->
        buildET
            tail
            (List.append
                (List.take (List.length acc - 1) acc)
                [ Application(
                      Application(BuiltIn("NotEqual", false, 2, []), List.last acc),
                      buildExpressionTree (Cons(right, Nil))
                  ) ])

    | Cons(Lexeme(KeyWord ">"), Cons(right, tail)) ->
        buildET
            tail
            (List.append
                (List.take (List.length acc - 1) acc)
                [ Application(
                      Application(BuiltIn("Greater", false, 2, []), List.last acc),
                      buildExpressionTree (Cons(right, Nil))
                  ) ])

    | Cons(Lexeme(KeyWord "<"), Cons(right, tail)) ->
        buildET
            tail
            (List.append
                (List.take (List.length acc - 1) acc)
                [ Application(
                      Application(BuiltIn("Less", false, 2, []), List.last acc),
                      buildExpressionTree (Cons(right, Nil))
                  ) ])

    | Cons(Lexeme(KeyWord "+"), Cons(right, tail)) ->
        buildET
            tail
            (List.append
                (List.take (List.length acc - 1) acc)
                [ Application(
                      Application(BuiltIn("Plus", false, 2, []), List.last acc),
                      buildExpressionTree (Cons(right, Nil))
                  ) ])

    | Cons(Lexeme(KeyWord "-"), Cons(right, tail)) ->
        buildET
            tail
            (List.append
                (List.take (List.length acc - 1) acc)
                [ Application(
                      Application(BuiltIn("Minus", false, 2, []), List.last acc),
                      buildExpressionTree (Cons(right, Nil))
                  ) ])

    | Cons(Lexeme(KeyWord "/"), Cons(right, tail)) ->
        buildET
            tail
            (List.append
                (List.take (List.length acc - 1) acc)
                [ Application(
                      Application(BuiltIn("Divide", false, 2, []), List.last acc),
                      buildExpressionTree (Cons(right, Nil))
                  ) ])


    | Cons(Lexeme(KeyWord "*"), Cons(right, tail)) ->
        buildET
            tail
            (List.append
                (List.take (List.length acc - 1) acc)
                [ Application(
                      Application(BuiltIn("Multiply", false, 2, []), List.last acc),
                      buildExpressionTree (Cons(right, Nil))
                  ) ])


    | Cons(Lexeme(Decimal value), tail) -> buildET tail (List.append acc [ Int_ value ])

    | Cons(Lexeme(Real value), tail) -> buildET tail (List.append acc [ Float_ value ])

    | Cons(Lexeme(ObjectName value), Cons(args, tail)) ->
        match args with
        | Cons(_, _) -> buildET tail (List.append acc [ buildAplTree (FromContext value) args ])
        | Lexeme _ -> buildET (Cons(args, tail)) (List.append acc [ FromContext value ])
        | _ -> failwith "Cannot apply"

    | Cons(Lexeme(ObjectName value), Nil) -> buildET Nil (List.append acc [ FromContext value ])

    | _ -> failwith "Unknown lexeme structure"

and buildExpressionTree (lst: lexemeList) = List.head (buildET lst List.Empty)

let parseNumber: Parser<lexeme, unit> =
    numberLiteral NumberLiteralOptions.AllowFraction ""
    |>> fun n ->
        if n.IsInteger then
            Decimal(int n.String)
        else
            Real(float n.String)

let lexemeParser =
    choice
        [ pstring "def" |>> KeyWord
          pstring "NIL" |>> KeyWord
          pstring "TRUE" |>> KeyWord
          pstring "FALSE" |>> KeyWord
          pstring "and" |>> KeyWord
          pstring "or" |>> KeyWord
          pstring "==" |>> KeyWord
          pstring "!=" |>> KeyWord
          pstring "!" |>> KeyWord
          pstring ">" |>> KeyWord
          pstring "<" |>> KeyWord
          pstring "+" |>> KeyWord
          pstring "-" |>> KeyWord
          pstring "*" |>> KeyWord
          pstring "/" |>> KeyWord
          pstring "Cond" |>> KeyWord
          pstring "Cycle" |>> KeyWord
          pstring "(" |>> KeyWord
          pstring ")" |>> KeyWord
          pstring "=" |>> KeyWord
          newline |>> fun _ -> KeyWord "\n"
          parseNumber
          many1Satisfy (fun c -> isLetter c || c = '_' || c = '-') |>> ObjectName
          eof >>% KeyWord "EOF" ]

let expressionParser =
    let rec parseExpr (acc: lexemeList) =
        parse {
            do! spaces
            let! l = lexemeParser

            match l with
            | KeyWord "(" ->
                let! nested = parseExpr emptyLexemeList
                return! parseExpr (Cons(reverse nested emptyLexemeList, acc))
            | KeyWord ")" -> return acc
            | KeyWord "\n" -> return! parseExpr acc
            | KeyWord "EOF" -> return acc
            | _ -> return! parseExpr (Cons(Lexeme l, acc))
        }

    parseExpr emptyLexemeList

let parseExpression expr =
    match run expressionParser expr with
    | Success(result, _, _) -> reverse result emptyLexemeList
    | Failure(err, _, _) -> failwith err

let readFile (path: string) =
    use reader = new IO.StreamReader(path)
    reader.ReadToEnd()

let runProgram (path: string) =
    runExpr (buildExpressionTree (parseExpression (readFile path)))

runProgram "./factorial.absapl"

import WideBook
import Lean.Elab.Command

open Lean Elab Command
open TwoLevels.Wide

namespace BookNotation

/-- Parse a first-order prefix expression made only of book constructors,
natural number literals and references in the active namespace. -/
def parse (ns : Name) (s : List String) : Option Expr := do
  let mut stack : List Expr := []
  for t in s.reverse do
    match t, stack with
    | "F", a :: b :: rest => stack := mkApp2 (mkConst ``Book.fork) a b :: rest
    | "L", w :: u :: v :: rest => stack := mkApp3 (mkConst ``Book.leaf) w u v :: rest
    | "F", _ | "L", _ => return ← none
    | _, _ =>
      if let some n := t.toNat? then
        stack := mkRawNatLit n :: stack
      else
        stack := mkConst (ns ++ Name.mkSimple t) :: stack
  let [x] := stack | none
  return x

/-- Shorthand for a series of noncomputable definitions of type Book.
Each declaration goes through the kernel. No proposition is asserted here. -/
elab "#book_data " data:str : command => do
  let ns ← getCurrNamespace
  liftCoreM do
    for line in data.getString.splitOn "\n" do
      if line.isEmpty then continue
      let v :: args := line.splitOn " " | throwError "expected a name"
      let some e := parse ns args | throwError "ill-formed book {v}"
      let h := getMaxHeight (← getEnv) e + 1
      addDecl <| .defnDecl {
        name := ns ++ Name.mkSimple v, levelParams := [], type := mkConst ``Book
        value := e, hints := .regular h, safety := .safe }

end BookNotation

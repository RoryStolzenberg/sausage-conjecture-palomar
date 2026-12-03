module

public meta import Lean

public meta section

/-!
# Cheap natural-number-list literals for generated certificates

The `List ℕ` companion of `Small/IntLit.lean`'s `int_list_def`: `nat_list_def L := "n₀ n₁ …"`
defines `L : List ℕ` by building the closed term (raw natural-number literals under
`List.cons`) and handing it to the kernel through `addDecl`, instead of elaborating each numeral
through `OfNat`. Nothing here is trusted: the kernel type-checks the definition, and every
certificate check is a separate `decide +kernel` on its value.

The definitions are added with `forceExpose := true`, so that under the module system their
values are exported to importing modules, whose `decide +kernel` checks unfold them.
-/

namespace Sausage.AllD.DPMid.NatLit

open Lean Elab Command Meta

/-- Parse whitespace/comma-separated natural numbers; `none` on any malformed token (the command
then fails). -/
def parseNats (s : String) : Option (List Nat) :=
  let toks := ((s.map (fun c => if c == ',' || c.isWhitespace then ' ' else c)).splitOn " ").filter
    (· ≠ "")
  toks.mapM String.toNat?

/-- `nat_list_def name := "…"` : `name : List ℕ`. -/
elab "nat_list_def " id:ident " := " s:str : command => do
  let some xs := parseNats s.getString | throwError "nat_list_def: malformed natural-number list"
  let declName := (← getCurrNamespace) ++ id.getId
  let natTy := mkConst ``Nat
  let value := xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) natTy (mkRawNatLit x) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) natTy)
  liftCoreM do
    addDecl (forceExpose := true) (Declaration.defnDecl
      { name := declName, levelParams := [], type := mkApp (mkConst ``List [Level.zero]) natTy,
        value := value, hints := ReducibilityHints.regular 0, safety := DefinitionSafety.safe })

/-! ### Tests -/

nat_list_def testN := "3, 1 0 7"

example : testN = [3, 1, 0, 7] := by decide
example : testN ≠ [3, 1, 0, 8] := by decide

end Sausage.AllD.DPMid.NatLit

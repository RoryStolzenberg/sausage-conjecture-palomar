module

public meta import Lean

public meta section

/-!
# Cheap integer-list literals for generated certificates

A generated DP row is mostly literal data (`P_i`, `S_i`, enclosure tables). Elaborating
`def P0 : List Int := [a₀, a₁, …]` costs ≈ 2–3 ms per element (each numeral goes through `OfNat`
instance elaboration and the term through the compiler), which was measured to
be 80 % of a row's build. These commands build the same closed term directly and hand it to the
kernel through `addDecl`:

* `int_list_def P0 := "a₀ a₁ …"` defines `P0 : List Int` (whitespace- or comma-separated);
* `int_pair_list_def C := "lo₀ hi₀ lo₁ hi₁ …"` defines `C : List (Int × Int)`.

Nothing here is trusted: the kernel type-checks the added definition, and every certificate
check is a separate `decide +kernel` on the definition's value. The term uses `Int.ofNat n` /
`Int.negSucc n` on raw natural-number literals (what `OfNat.ofNat` unfolds to), and no code is
compiled for it (the definitions are noncomputable data; `decide +kernel` never runs compiled code).

The definitions are added with `forceExpose := true`, so that under the module system their
values are exported to importing modules, whose `decide +kernel` checks unfold them.
-/

namespace Sausage.Small.DP.IntLit

open Lean Elab Command Meta

/-- The kernel term of an integer literal. -/
def intExpr (n : Int) : Expr :=
  if 0 ≤ n then mkApp (mkConst ``Int.ofNat) (mkRawNatLit n.toNat)
  else mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-n - 1).toNat)

/-- Parse whitespace/comma-separated integers; `none` on any malformed token (the command then
fails — absence is never a default value). -/
def parseInts (s : String) : Option (List Int) :=
  let toks := ((s.map (fun c => if c == ',' || c.isWhitespace then ' ' else c)).splitOn " ").filter
    (· ≠ "")
  toks.mapM String.toInt?

def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

def addDataDef (declName : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM do
    addDecl (forceExpose := true) (Declaration.defnDecl
      { name := declName, levelParams := [], type := type, value := value,
        hints := ReducibilityHints.regular 0, safety := DefinitionSafety.safe })

/-- `int_list_def name := "…"` : `name : List Int`. -/
elab "int_list_def " id:ident " := " s:str : command => do
  let some xs := parseInts s.getString | throwError "int_list_def: malformed integer list"
  let declName := (← getCurrNamespace) ++ id.getId
  let intTy := mkConst ``Int
  addDataDef declName (mkApp (mkConst ``List [Level.zero]) intTy) (listExpr intTy (xs.map intExpr))

/-- `int_pair_list_def name := "lo₀ hi₀ lo₁ hi₁ …"` : `name : List (Int × Int)`. -/
elab "int_pair_list_def " id:ident " := " s:str : command => do
  let some xs := parseInts s.getString | throwError "int_pair_list_def: malformed integer list"
  if xs.length % 2 != 0 then throwError "int_pair_list_def: odd number of integers"
  let declName := (← getCurrNamespace) ++ id.getId
  let intTy := mkConst ``Int
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) intTy intTy
  let rec pairs : List Int → List Expr
    | a :: b :: rest => mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) intTy intTy
        (intExpr a) (intExpr b) :: pairs rest
    | _ => []
  addDataDef declName (mkApp (mkConst ``List [Level.zero]) pairTy) (listExpr pairTy (pairs xs))

/-! ### Tests: the term is the one the ordinary literal elaborates to (up to `OfNat`). -/

int_list_def testL := "3, -1 0 -7"
int_pair_list_def testP := "1 2 -3 -4"

example : testL = [3, -1, 0, -7] := by decide
example : testP = [(1, 2), (-3, -4)] := by decide
example : testL ≠ [3, -1, 0, 7] := by decide

end Sausage.Small.DP.IntLit

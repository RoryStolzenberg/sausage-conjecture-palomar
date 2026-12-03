module

public import SausageLean.DPMid.Target
public import SausageLean.Small.DPFamSplit

@[expose] public section

/-!
# The family and row gates in parts (for `J ≥ 800`)

One `decide` of `famCheck` at `J = 2400` retained more than 26 GB in the kernel (measured): the
grid walk, the band-coefficient lookups and the slope walk all sit in one declaration. Here each
gate is split into slices that are separate theorems of a generated module: the grid walk and the
slope walk by `take`/`drop` (`gridCheckG_split`, `gTabWalk_split`), the index ranges by
`allRange` (`Small/DPFamSplit.lean`); `famCheck_of_parts`, `rowCheck_of_parts` and
`bandsMatch_of_parts` reassemble the gates. Nothing is new about what is checked.
-/

namespace Sausage.AllD.DPMid

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.DP

/-- `gridCheckG` on a slice of the tables (no end condition). -/
def gridPartG (d J : Nat) (IZ : DI) :
    Nat → List (Int × Int) → List (Int × Int) → List (Int × Int) → Bool
  | _, [], [], [] => true
  | m, g :: gs, c :: cs, s :: ss =>
      let X := gridX 64 J m
      let SC := Fast.sinCosTab 64 X 2
      let E := clamp01M (halve (mul 64 (jsinG 64 (d - 2) X SC.1 (mul 64 SC.1 SC.1) SC.2) IZ) 16)
      let Ch := halve SC.2 16
      let Sh := halve SC.1 16
      (ile g.1 E.lo && ile E.hi g.2) && (ile c.1 Ch.lo && ile Ch.hi c.2) &&
        (ile s.1 Sh.lo && ile Sh.hi s.2) && gridPartG d J IZ (m + 1) gs cs ss
  | _, _, _, _ => false

theorem gridCheckG_split {d J : Nat} {IZ : DI} (w : Nat) :
    ∀ {m : Nat} {Cb cT sT : List (Int × Int)}, w ≤ Cb.length →
      gridPartG d J IZ m (Cb.take w) (cT.take w) (sT.take w) = true →
      gridCheckG d J IZ (m + w) (Cb.drop w) (cT.drop w) (sT.drop w) = true →
      gridCheckG d J IZ m Cb cT sT = true := by
  induction w with
  | zero =>
    intro m Cb cT sT _ _ h2
    simpa using h2
  | succ w ih =>
    intro m Cb cT sT hw h1 h2
    rcases Cb with _ | ⟨g, Cb⟩
    · simp at hw
    rcases cT with _ | ⟨c, cT⟩ <;> rcases sT with _ | ⟨s, sT⟩ <;>
      simp only [List.take_succ_cons, List.take_nil, gridPartG] at h1
    all_goals try exact absurd h1 Bool.false_ne_true
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨hhead, hrest⟩ := h1
      simp only [List.drop_succ_cons] at h2
      have h2' : gridCheckG d J IZ (m + 1 + w) (Cb.drop w) (cT.drop w) (sT.drop w) = true := by
        rw [show m + 1 + w = m + (w + 1) by omega]; exact h2
      have htail := ih (by simp at hw; omega) hrest h2'
      simp only [gridCheckG, Bool.and_eq_true]
      exact ⟨hhead, htail⟩

/-- `gTabWalk` on a slice (no end condition). -/
def gTabPart (d J : Nat) (IZM : DI) : Nat → List Int → List (Int × Int) → Bool
  | _, [], _ => true
  | m, v :: vs, s :: ss =>
      ile (mul PM (mul PM (divNat (piI PM) J) IZM) (powSq PM (clamp0 ⟨s.1, s.2⟩) 8 (d - 2))).hi v &&
        gTabPart d J IZM (m + 1) vs ss
  | _, _ :: _, [] => false

theorem gTabWalk_split {d J : Nat} {IZM : DI} (w : Nat) :
    ∀ {m : Nat} {gs : List Int} {ss : List (Int × Int)}, w ≤ gs.length →
      gTabPart d J IZM m (gs.take w) ss = true →
      FamG.gTabWalk d J IZM (m + w) (gs.drop w) (ss.drop w) = true →
      FamG.gTabWalk d J IZM m gs ss = true := by
  induction w with
  | zero =>
    intro m gs ss _ _ h2
    simpa using h2
  | succ w ih =>
    intro m gs ss hw h1 h2
    rcases gs with _ | ⟨v, gs⟩
    · simp at hw
    rcases ss with _ | ⟨s, ss⟩
    · simp [gTabPart] at h1
    simp only [List.take_succ_cons, gTabPart, Bool.and_eq_true] at h1
    obtain ⟨hhead, hrest⟩ := h1
    simp only [List.drop_succ_cons] at h2
    have h2' : FamG.gTabWalk d J IZM (m + 1 + w) (gs.drop w) (ss.drop w) = true := by
      rw [show m + 1 + w = m + (w + 1) by omega]; exact h2
    have hrest' : gTabPart d J IZM (m + 1) (gs.take w) ss = true := hrest
    have htail := ih (by simp at hw; omega) hrest' h2'
    simp only [FamG.gTabWalk, Bool.and_eq_true]
    exact ⟨hhead, htail⟩

theorem famCheck_of_parts {F : FamG} (h1 : F.shapeCheck = true)
    (h2 : invCheck 64 (zEncl F.d) F.IZ = true)
    (h3 : gridCheckG F.d F.J F.IZ 0 F.Cbar F.cosT F.sinT = true)
    (h4 : allRange F.bCheckAt 0 F.n = true) (h5 : F.x0Check = true) (h6 : F.ithetaCheck = true)
    (h7 : FamG.gTabWalk F.d F.J F.IZM 0 F.gTab F.sinT = true) : F.famCheck = true := by
  unfold FamG.famCheck
  rw [h1, h2, h3, allIdx_of_allRange h4, h5, h6, h7]; rfl

theorem rowCheck_of_parts {F : FamG} {R : RowG}
    (h1 : (decide (1 ≤ R.k) && decide (R.ML.length = F.n + 1) && decide (R.aL.length = F.n + 1) &&
      decide (R.fL.length = F.n + 1) && R.startCheck F) = true)
    (h2 : allRange (R.bandCheckAt F) 0 (F.n + 1) = true) (h3 : R.deltaCheck F = true) :
    R.rowCheck F = true := by
  unfold RowG.rowCheck
  rw [h1, allIdx_of_allRange h2, h3]; rfl

theorem bandsMatch_of_parts {F : FamG} {R : RowG} {C : DPCertBar}
    (h1 : (decide (C.p = PM) && decide (C.J = F.J) && decide (C.js = R.js) &&
      decide (C.s = R.k * F.sInt) && decide (C.deltaHi = R.deltaHi) &&
      decide (C.target = R.target) && decide (C.lastInD = decide (F.itheta ≤ F.n)) &&
      decide (C.bands.length = F.n)) = true)
    (h2 : allRange (bandsMatchAt F R C) 0 F.n = true) : bandsMatch F R C = true := by
  unfold bandsMatch
  rw [h1, allIdx_of_allRange h2]; rfl

end Sausage.AllD.DPMid

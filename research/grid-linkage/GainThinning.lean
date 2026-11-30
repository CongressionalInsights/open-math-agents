import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Uniform thinning for the signed multiplicative gains of a family of marked triples. -/

namespace GainThinning

open Finset
open scoped Classical

/-- The two floors have the same residue modulo eight, so their arguments
differ from a multiple of eight by strictly less than one. -/
theorem near_period (p q : ℝ) (h : (⌊p⌋ : ZMod 8) = (⌊q⌋ : ZMod 8)) :
    ∃ j : ℤ, |p - q - 8 * (j : ℝ)| < 1 := by
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 8).mp h.symm)
  have hcast : (⌊p⌋ : ℝ) - (⌊q⌋ : ℝ) = 8 * (j : ℝ) := by exact_mod_cast hj
  refine ⟨j, abs_lt.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [Int.floor_le p, Int.lt_floor_add_one p, Int.floor_le q, Int.lt_floor_add_one q]

/-- Compare a shadow triangle with the carrier containing its base. Its base
weight cancels, leaving two floor errors of magnitude strictly below one. -/
theorem gain_in_bin (s : ℝ) (a b a₀ b₀ d : ℝˣ) (h₀ : a₀ * d = b₀)
    (ha : (0 < (a : ℝ)) ↔ 0 < (a₀ : ℝ))
    (hb : (0 < (b : ℝ)) ↔ 0 < (b₀ : ℝ))
    (hA : (⌊s * Real.log (a : ℝ)⌋ : ZMod 8) = (⌊s * Real.log (a₀ : ℝ)⌋ : ZMod 8))
    (hB : (⌊s * Real.log (b : ℝ)⌋ : ZMod 8) = (⌊s * Real.log (b₀ : ℝ)⌋ : ZMod 8)) :
    0 < ((a * d / b : ℝˣ) : ℝ) ∧
      ∃ j : ℤ, |s * Real.log ((a * d / b : ℝˣ) : ℝ) - 8 * (j : ℝ)| < 2 := by
  have hval : (a₀ : ℝ) * (d : ℝ) = (b₀ : ℝ) := congrArg Units.val h₀
  have hsign (u v : ℝˣ) (h : (0 < (u : ℝ)) ↔ 0 < (v : ℝ)) :
      SignType.sign (u : ℝ) = SignType.sign (v : ℝ) := by
    rcases lt_or_gt_of_ne u.ne_zero with hn | hp
    · exact (sign_neg hn).trans (sign_neg (lt_of_le_of_ne
        (le_of_not_gt (fun hv => hn.not_gt (h.mpr hv))) v.ne_zero)).symm
    · exact (sign_pos hp).trans (sign_pos (h.mp hp)).symm
  have hs : SignType.sign ((a : ℝ) * (d : ℝ)) = SignType.sign (b : ℝ) := by
    rw [sign_mul, hsign a a₀ ha, ← sign_mul, hval, hsign b b₀ hb]
  simp only [Units.val_div_eq_div_val, Units.val_mul]
  constructor
  · rcases lt_or_gt_of_ne b.ne_zero with hn | hp
    · exact div_pos_of_neg_of_neg (sign_eq_neg_one_iff.mp (hs.trans (sign_neg hn))) hn
    · exact div_pos (sign_eq_one_iff.mp (hs.trans (sign_pos hp))) hp
  · obtain ⟨i, hi⟩ := near_period _ _ hA
    obtain ⟨j, hj⟩ := near_period _ _ hB
    refine ⟨i - j, ?_⟩
    have hlog : Real.log (b₀ : ℝ) = Real.log (a₀ : ℝ) + Real.log (d : ℝ) := by
      rw [← hval, Real.log_mul a₀.ne_zero d.ne_zero]
    rw [Real.log_div (mul_ne_zero a.ne_zero d.ne_zero) b.ne_zero, Real.log_mul a.ne_zero d.ne_zero]
    rw [hlog] at hj
    rw [abs_lt] at hi hj ⊢
    push_cast
    constructor <;> linarith only [hi.1, hi.2, hj.1, hj.2]

/-- A bounded finite alphabet always has a fiber at least as large as its average. -/
theorem large_fiber {E C : Type*} [Fintype C] [Nonempty C] (T : Finset E) (color : E → C) :
    ∃ c : C, T.card ≤ (T.filter fun e => color e = c).card * Fintype.card C := by
  classical
  obtain ⟨c, _, hc⟩ := univ.exists_max_image (fun k => (T.filter fun e => color e = k).card)
    (univ_nonempty : (univ : Finset C).Nonempty)
  refine ⟨c, ?_⟩
  simpa using (card_le_mul_card_image_of_maps_to
    (s := T) (t := (univ : Finset C)) (f := color) (fun _ _ => mem_univ _) _ hc)

/-- Select a common color on each side, with an explicit bound on the loss. -/
theorem side_color_fiber {V C : Type} [Fintype C] [Nonempty C] (U : Finset (V × V × V))
    (A B : V → V → C) :
    ∃ T ⊆ U, U.card ≤ T.card * (Fintype.card C) ^ 2 ∧
      ∃ ca cb : C, ∀ e ∈ T, A e.1 e.2.2 = ca ∧ B e.2.1 e.2.2 = cb := by
  classical
  let f (e : V × V × V) := (A e.1 e.2.2, B e.2.1 e.2.2)
  obtain ⟨⟨ca, cb⟩, hc⟩ := large_fiber U f
  refine ⟨U.filter (fun e => f e = (ca, cb)), filter_subset _ _, ?_, ca, cb, ?_⟩
  · refine hc.trans_eq ?_
    rw [Fintype.card_prod, pow_two]
    apply congrArg (fun n : ℕ => n * (Fintype.card C * Fintype.card C))
    apply congrArg Finset.card
    ext e
    simp
  · intro e he
    exact Prod.mk.inj (mem_filter.mp he).2

/-- Each positive non-unit from a finite menu has an explicit separating
scale. Its scaled logarithm is exactly halfway between multiples of eight. -/
theorem menu_scales (K : Finset ℝˣ) :
    ∃ s : Fin K.card → ℝ, ∀ u ∈ K, 0 < (u : ℝ) → u ≠ 1 →
      ∃ i, ∀ j : ℤ, 2 ≤ |s i * Real.log (u : ℝ) - 8 * (j : ℝ)| := by
  classical
  let e : K ≃ Fin K.card := K.equivFin
  refine ⟨fun i => 4 / Real.log ((e.symm i).1 : ℝ), ?_⟩
  intro u hu hp hunit
  have hlog : Real.log (u : ℝ) ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h
    · exact u.ne_zero h
    · exact hunit (Units.ext h)
    · linarith
  refine ⟨e ⟨u, hu⟩, ?_⟩
  intro j
  simp only [Equiv.symm_apply_apply, div_mul_cancel₀ _ hlog]
  rcases le_or_gt j 0 with hj | hj
  · apply le_trans _ (le_abs_self _)
    have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    linarith
  · have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
    exact le_trans (by linarith : (2 : ℝ) ≤ -(4 - 8 * (j : ℝ))) (neg_le_abs _)

/-- A dense collection of balanced carriers whose nontrivial positive shadow
gains are detected by finitely many logarithmic scales contains a dense
subcollection with gain exactly one on every shadow triangle. -/
theorem thin_separated
    (fiber : ∀ (V C : Type) [Fintype C] [Nonempty C] (U : Finset (V × V × V))
      (A B : V → V → C), ∃ T ⊆ U, U.card ≤ T.card * (Fintype.card C) ^ 2 ∧
        ∃ ca cb : C, ∀ e ∈ T, A e.1 e.2.2 = ca ∧ B e.2.1 e.2.2 = cb)
    {V : Type} (m : ℕ) (s : Fin m → ℝ) (U : Finset (V × V × V)) (a b d : V → V → ℝˣ)
    (balanced : ∀ e ∈ U, a e.1 e.2.2 * d e.1 e.2.1 = b e.2.1 e.2.2)
    (gap : ∀ x y z, (∃ w, (x,y,w) ∈ U) → (∃ w, (x,w,z) ∈ U) → (∃ w, (w,y,z) ∈ U) →
      let g := a x z * d x y / b y z
      0 < (g : ℝ) → g ≠ 1 → ∃ i, ∀ j : ℤ, 2 ≤ |s i * Real.log (g : ℝ) - 8 * (j : ℝ)|) :
    ∃ T ⊆ U, U.card ≤ T.card * (2 * 8 ^ m) ^ 2 ∧
      ∀ x y z, (∃ w, (x,y,w) ∈ T) → (∃ w, (x,w,z) ∈ T) → (∃ w, (w,y,z) ∈ T) →
        a x z * d x y / b y z = 1 := by
  classical
  let tag (u : ℝˣ) : Bool × (Fin m → ZMod 8) :=
    (decide (0 < (u : ℝ)), fun i => (⌊s i * Real.log (u : ℝ)⌋ : ZMod 8))
  obtain ⟨T, hT, hcount, ca, cb, htags⟩ := fiber V _
    U (fun x z => tag (a x z)) (fun y z => tag (b y z))
  refine ⟨T, hT, ?_, ?_⟩
  · simpa [Fintype.card_prod, Fintype.card_fun] using hcount
  · intro x y z ⟨w, hw⟩ ⟨v, hv⟩ ⟨t, ht⟩
    have ha := ((htags (x,v,z) hv).1).trans ((htags (x,y,w) hw).1).symm
    have hb := ((htags (t,y,z) ht).2).trans ((htags (x,y,w) hw).2).symm
    have signA : (0 < (a x z : ℝ)) ↔ 0 < (a x w : ℝ) := by simpa [tag] using congrArg Prod.fst ha
    have signB : (0 < (b y z : ℝ)) ↔ 0 < (b y w : ℝ) := by simpa [tag] using congrArg Prod.fst hb
    have base := balanced (x,y,w) (hT hw)
    have positive := (gain_in_bin 0 (a x z) (b y z) (a x w) (b y w) (d x y)
      base signA signB (by simp) (by simp)).1
    by_contra h
    obtain ⟨i, hi⟩ := gap x y z ⟨w, hT hw⟩ ⟨v, hT hv⟩ ⟨t, hT ht⟩ positive h
    obtain ⟨j, hj⟩ := (gain_in_bin (s i) (a x z) (b y z) (a x w) (b y w) (d x y)
      base signA signB (congrFun (congrArg Prod.snd ha) i) (congrFun (congrArg Prod.snd hb) i)).2
    exact (not_lt_of_ge (hi j)) hj

/-- Finite-menu form, including the empty family and a menu of size zero. -/
theorem thin_finite_menu {V : Type} (U : Finset (V × V × V)) (a b d : V → V → ℝˣ)
    (K : Finset ℝˣ)
    (balanced : ∀ e ∈ U, a e.1 e.2.2 * d e.1 e.2.1 = b e.2.1 e.2.2)
    (menu : ∀ x y z, (∃ w, (x,y,w) ∈ U) → (∃ w, (x,w,z) ∈ U) → (∃ w, (w,y,z) ∈ U) →
      a x z * d x y / b y z ∈ K) :
    ∃ T ⊆ U, U.card ≤ T.card * (2 * 8 ^ K.card) ^ 2 ∧
      ∀ x y z, (∃ w, (x,y,w) ∈ T) → (∃ w, (x,w,z) ∈ T) → (∃ w, (w,y,z) ∈ T) →
        a x z * d x y / b y z = 1 := by
  obtain ⟨s, hs⟩ := menu_scales K
  exact thin_separated (fun _ _ _ _ => side_color_fiber) _ s U a b d balanced
    (fun x y z hxy hxz hyz => hs _ (menu x y z hxy hxz hyz))

/-- A gain-one triangle gives one nonzero homogeneous vector on each of
the three cevians, including when their projective intersection is at infinity. -/
theorem concurrent_witnesses {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y z : E) (a b d : ℝ) (balanced : a * d = b)
    (independent : ∀ p q : ℝ, z ≠ p • x + q • y) :
    ∃ P : E, P ≠ 0 ∧ P = z - a • (x + d • y) ∧
      P = (z - a • x) - b • y ∧ P = (z - b • y) - a • x := by
  refine ⟨z - (a • x + b • y), sub_ne_zero.mpr (independent a b), ?_, ?_, ?_⟩
  · rw [smul_add, smul_smul, balanced]
  · abel
  · abel

/-- If every flat subfamily is too small, each prescribed list of scales has
one positive non-unit shadow gain close to a period at every scale at once. -/
theorem near_unit_shadow {V : Type} (m : ℕ) (U : Finset (V × V × V)) (a b d : V → V → ℝˣ)
    (balanced : ∀ e ∈ U, a e.1 e.2.2 * d e.1 e.2.1 = b e.2.1 e.2.2)
    (small : ∀ T ⊆ U, (∀ x y z, (∃ w, (x,y,w) ∈ T) → (∃ w, (x,w,z) ∈ T) →
      (∃ w, (w,y,z) ∈ T) → a x z * d x y / b y z = 1) →
        T.card * (2 * 8 ^ m) ^ 2 < U.card) (s : Fin m → ℝ) :
    ∃ x y z, (∃ w, (x,y,w) ∈ U) ∧ (∃ w, (x,w,z) ∈ U) ∧ (∃ w, (w,y,z) ∈ U) ∧
      let g := a x z * d x y / b y z
      0 < (g : ℝ) ∧ g ≠ 1 ∧ ∀ i, ∃ j : ℤ, |s i * Real.log (g : ℝ) - 8 * (j : ℝ)| < 2 := by
  classical
  by_contra missing
  have gap : ∀ x y z, (∃ w, (x,y,w) ∈ U) → (∃ w, (x,w,z) ∈ U) → (∃ w, (w,y,z) ∈ U) →
      let g := a x z * d x y / b y z
      0 < (g : ℝ) → g ≠ 1 → ∃ i, ∀ j : ℤ, 2 ≤ |s i * Real.log (g : ℝ) - 8 * (j : ℝ)| := by
    intro x y z hxy hxz hyz g hp hn
    by_contra! h
    exact missing ⟨x, y, z, hxy, hxz, hyz, hp, hn, h⟩
  obtain ⟨T, hT, hcard, hone⟩ :=
    thin_separated (fun _ _ _ _ => side_color_fiber) m s U a b d balanced gap
  exact (not_lt_of_ge hcard) (small T hT hone)

end GainThinning

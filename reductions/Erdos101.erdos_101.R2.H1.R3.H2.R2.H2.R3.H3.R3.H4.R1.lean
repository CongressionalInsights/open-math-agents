import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R3
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! A logarithmic separation criterion for the triangle gains of four-point carriers. -/

-- Credit: @CongressionalInsights

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R3_H4_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

/-- On a dense subfamily, each positive non-unit shadow gain is at least two
units away from a multiple of eight at one of a bounded number of log scales. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ m : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
  (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
  line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
  (∀ e ∈ T₁,
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
  (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
  ∀ a b d : S → S → ℝˣ,
  (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
  (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
  d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
  ∃ U ⊆ T₁, η * (S.card : ℝ) ^ 2 ≤ U.card ∧ ∃ s : Fin m → ℝ,
    ∀ x y z, (∃ w, (x,y,w) ∈ U) → (∃ w, (x,w,z) ∈ U) → (∃ w, (w,y,z) ∈ U) →
      let g := a x z * d x y / b y z
      0 < (g : ℝ) → g ≠ 1 → ∃ i, ∀ j : ℤ, 2 ≤ |s i * Real.log (g : ℝ) - 8 * (j : ℝ)|

/-- Simultaneous finite coloring of the two sides of a family of triples. -/
def H2 : Prop :=
  ∀ (V C : Type) [Fintype C] [Nonempty C] (U : Finset (V × V × V)) (A B : V → V → C),
    ∃ T ⊆ U, U.card ≤ T.card * (Fintype.card C) ^ 2 ∧
      ∃ ca cb : C, ∀ e ∈ T, A e.1 e.2.2 = ca ∧ B e.2.1 e.2.2 = cb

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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R3.H4 := by
  intro hgap hfiber _ _ _ η₀ hη₀
  obtain ⟨m, ρ, hρ, N, hN⟩ := hgap η₀ hη₀
  let M : ℕ := (2 * 8 ^ m) ^ 2
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  refine ⟨1, ρ / M, div_pos hρ hM, N, ?_⟩
  intro S hS hcap T₁ hdj hsize hinj hlines hroles hdegrees a b d hcoeff
  obtain ⟨U, hU, hmass, s, hs⟩ :=
    hN S hS hcap T₁ hdj hsize hinj hlines hroles hdegrees a b d hcoeff
  have hbal : ∀ e ∈ U, a e.1 e.2.2 * d e.1 e.2.1 = b e.2.1 e.2.2 := by
    intro e he
    rw [(hcoeff e (hU he)).2.2]
    simp
  obtain ⟨T, hT, hcount, hone⟩ := thin_separated hfiber m s U a b d hbal hs
  refine ⟨T, hT.trans hU, ?_, {1}, by simp, ?_⟩
  · have hn : (U.card : ℝ) ≤ (T.card : ℝ) * M := by exact_mod_cast hcount
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    exact hmass.trans hn
  · intro x y z hxy hxz hyz
    simpa only [Finset.mem_singleton] using hone x y z hxy hxz hyz

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R3_H4_R1

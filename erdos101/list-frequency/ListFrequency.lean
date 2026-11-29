import Mathlib

/-! Two finite estimates for the cross-ratio list condition and its dual grid. -/
namespace Erdos101ListFrequency
open scoped BigOperators Classical

section Frequency
variable {V E I : Type*} [DecidableEq E]
variable (on : V → E → Prop) [DecidableRel on]

/-- Keep the carriers for a listed color after deleting the carriers incident
to any infrequent listed mark. Frequency is measured in the whole color class. -/
noncomputable def trimmed (P : Finset V) (F A : Finset E) (t : ℕ) : Finset E :=
  F \ P.biUnion (fun p => if (A.filter (on p)).card < t then A.filter (on p) else ∅)

theorem trim_cost (P : Finset V) (F A : Finset E) (t : ℕ) :
    F.card ≤ (trimmed on P F A t).card + P.card*t := by
  classical
  let B := fun p => if (A.filter (on p)).card < t then A.filter (on p) else ∅
  change F.card ≤ (F \ P.biUnion B).card + _
  apply Finset.card_le_card_sdiff_add_card.trans
  apply Nat.add_le_add_left
  calc
    (P.biUnion B).card ≤ ∑ p ∈ P, (B p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, t := by
      apply Finset.sum_le_sum
      intro p _
      dsimp [B]
      split_ifs with h
      · exact h.le
      · simp
    _ = _ := by simp

theorem retained_heavy {P : Finset V} {F A : Finset E} {t : ℕ} (hFA : F ⊆ A)
    {e : E} (he : e ∈ trimmed on P F A t) {p : V} (hp : p ∈ P) (hpe : on p e) :
    t ≤ (A.filter (on p)).card := by
  classical
  obtain ⟨hF,hbad⟩ := Finset.mem_sdiff.mp he
  by_contra! h
  apply hbad
  exact Finset.mem_biUnion.mpr ⟨p,hp,by simpa [h] using Finset.mem_filter.mpr ⟨hFA hF,hpe⟩⟩

theorem trim_total (R : Finset I) (P : I → Finset V) (F A : I → Finset E) (t : ℕ) :
    ∑ i ∈ R, (F i).card ≤ (∑ i ∈ R, (trimmed on (P i) (F i) (A i) t).card) +
      (∑ i ∈ R, (P i).card)*t := by
  simpa only [← Finset.sum_add_distrib, Finset.sum_mul] using
    Finset.sum_le_sum (fun i (_ : i ∈ R) => trim_cost on (P i) (F i) (A i) t)

/-- A positive local threshold buys all heavy lists within a total incidence budget. -/
theorem heavy_budget (P : I → Finset V) (R : Finset I) (d : I → V → ℕ)
    (t : ℕ) (ht : ∀ i ∈ R, ∀ p ∈ P i, t ≤ d i p) :
    t * (∑ i ∈ R, (P i).card) ≤ ∑ i ∈ R, ∑ p ∈ P i, d i p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  simpa [mul_comm] using Finset.sum_le_sum (fun p hp => ht i hi p hp)

end Frequency

open Polynomial

/-- A fixed value of a nonconstant quotient of degree at most s has at most
s preimages on a finite affine section. -/
theorem quotient_fiber (f g : ℝ[X]) (v : ℝ) (s : ℕ) (T : Finset ℝ)
    (hf : f.natDegree ≤ s) (hg : g.natDegree ≤ s) (hne : f ≠ C v * g)
    (he : ∀ t ∈ T, f.eval t = v*g.eval t) : T.card ≤ s := by
  by_contra! h
  apply hne
  apply eq_of_natDegree_lt_card_of_eval_eq' f (C v*g) T
  · intro t ht
    simpa using he t ht
  · have hmul : (C v*g).natDegree ≤ s :=
      (natDegree_C_mul_le v g).trans hg
    exact lt_of_le_of_lt (max_le hf hmul) h

/-- At a grid point take the two coordinate axes as a basis of the dual
pencil. The remaining two directions have coordinates (p,q) and (u,v).
Their bracket cross-ratio at value r is exactly the cofactor equation. -/
theorem pencil_brackets (p q u v r : ℝ) :
    ((1:ℝ)*q - 0*p)*(0*v-1*u) = r*((1*v-0*u)*(0*q-1*p)) ↔
      q*u = r*(v*p) := by constructor <;> intro h <;> linarith only [h]

/-- Evaluation of a binary section along the fourth line. Its common
simple factor cancels in the ratio of the two directional derivatives. -/
theorem transversal_derivatives (h f g : ℝ[X]) (z : ℝ) (hz : h.eval z = 0)
    (hs : h.derivative.eval z ≠ 0) (hg : g.eval z ≠ 0) :
    (h*f).derivative.eval z / (h*g).derivative.eval z = f.eval z / g.eval z := by
  simp only [derivative_mul, eval_add, eval_mul, hz, zero_mul, add_zero]
  field_simp

/-- A depressed cubic with roots affinely normalized from (0,1,w) has
quadratic and constant coefficients S and T after the common scale. -/
def S {K : Type*} [Field K] (w : K) := -(w^2-w+1)/3
def T {K : Type*} [Field K] (w : K) := (1+w)*(2-w)*(2*w-1)/27

theorem normalized_root {K : Type*} [Field K] [CharZero K] (w : K) :
    (-(1+w)/3)^3 + S w * (-(1+w)/3) + T w = 0 := by
  unfold S T
  ring

/-- An identity of the symmetric shape invariants would exhibit an actual
root over the base field, also when the base field is the rational functions. -/
theorem rational_root_of_shape_identity {K : Type*} [Field K] [CharZero K]
    (p q w : K) (hp : p ≠ 0) (hq : q ≠ 0) (hs : S w ≠ 0) (ht : T w ≠ 0)
    (h : q^2*(S w)^3 = p^3*(T w)^2) :
    ∃ z : K, z^3+p*z+q = 0 := by
  let l := q*S w/(p*T w)
  have hl2 : l^2*S w = p := by
    dsimp [l]
    field_simp
    linear_combination h
  have hl3 : l^3*T w = q := by
    calc
      _ = (l^2*S w)*(l*T w/S w) := by field_simp
      _ = q := by rw [hl2]; dsimp [l]; field_simp
  let a := -(1+w)/3
  refine ⟨l*a,?_⟩
  calc
    _ = l^3*(a^3+S w*a+T w) := by rw [← hl2, ← hl3]; ring
    _ = 0 := by rw [show a^3+S w*a+T w=0 from normalized_root w, mul_zero]

/-- The interpolation cost for k distinct pencil directions on a cubic. -/
theorem cubic_pencil_count (m k : ℕ) (hk : k ≤ m)
    (f : ℝ[X]) (hf : f ≠ 0) (hd : f.natDegree ≤ 6 + 6*(m-k))
    (Z : Finset ℝ) (hZ : Z.card = k) (hz : ∀ t ∈ Z, f.eval t = 0) :
    7*k ≤ 6*m + 6 := by
  have hc : Z.card ≤ f.natDegree := by
    by_contra! h
    exact hf (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f Z hz h)
  omega

#print axioms rational_root_of_shape_identity
#print axioms cubic_pencil_count

#print axioms trim_total
#print axioms retained_heavy
#print axioms heavy_budget
#print axioms quotient_fiber
#print axioms pencil_brackets
#print axioms transversal_derivatives
end Erdos101ListFrequency

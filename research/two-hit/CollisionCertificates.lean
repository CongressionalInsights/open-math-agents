import Mathlib

namespace CollisionCertificates
open Finset

def boundaryMap {E V : Type*} [Fintype E] (row : E → V → ℤ) :
    (E → ℤ) →ₗ[ℤ] (V → ℤ) where
  toFun t v := ∑ e, t e * row e v
  map_add' t s := by ext v; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c t := by ext v; simp [mul_assoc, Finset.mul_sum]

/-- Exact criterion in the quotient over the integers. All coefficients
in a witness are indexed by the original input edges. -/
theorem collision_iff {E V : Type*} [Fintype E] [DecidableEq V]
    (row : E → V → ℤ) (x y : V) :
    (boundaryMap row).range.mkQ (Pi.single x (1 : ℤ)) =
      (boundaryMap row).range.mkQ (Pi.single y (1 : ℤ)) ↔
    ∃ t : E → ℤ, ∀ v, ∑ e, t e * row e v =
      (if v = x then 1 else 0) - (if v = y then 1 else 0) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  change (∃ t, boundaryMap row t = Pi.single x 1 - Pi.single y 1) ↔ _
  apply exists_congr
  intro t
  rw [funext_iff]
  simp only [boundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Pi.single_apply, eq_comm]

/-- An integer flow with the prescribed boundary forces equality of the
two labels in every abelian group, including groups with torsion. -/
theorem boundary_forces {E V G : Type*} [Fintype V] [DecidableEq V] [AddCommGroup G]
    (edges : Finset E) (coeff : E → ℤ) (row : E → V → ℤ)
    (labels : V → G) (src dst : V)
    (law : ∀ e ∈ edges, ∑ v, row e v • labels v = 0)
    (boundary : ∀ v, ∑ e ∈ edges, coeff e * row e v =
      (if v = src then 1 else 0) - (if v = dst then 1 else 0)) :
    labels src = labels dst := by
  classical
  have zero : (∑ e ∈ edges, coeff e • (∑ v, row e v • labels v)) = 0 :=
    sum_eq_zero (fun e he => by rw [law e he, smul_zero])
  simp only [Finset.smul_sum, smul_smul] at zero
  rw [sum_comm] at zero
  simp only [← Finset.sum_smul, boundary, sub_smul, sum_sub_distrib] at zero
  simpa [ite_smul, sub_eq_zero] using zero

/-- A path with the same multiset of forward and backward pins has
equal first-role endpoint labels. The order of the two pin lists can differ. -/
theorem path_collision {G : Type*} [AddCommGroup G] (n : ℕ) (a b p q : ℕ → G)
    (left : ∀ i < n, a i + b i = p i)
    (right : ∀ i < n, a (i+1) + b i = q i)
    (balance : ∑ i ∈ range n, p i = ∑ i ∈ range n, q i) : a 0 = a n := by
  have step : ∀ i < n, q i - p i = a (i+1) - a i := by
    intro i hi
    rw [← left i hi, ← right i hi]
    abel
  have telescopes (j : ℕ) : ∑ i ∈ range j, (a (i+1) - a i) = a j - a 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, ih]; abel
  have eq := sum_congr rfl (fun i hi => step i (mem_range.mp hi))
  rw [sum_sub_distrib, ← balance, sub_self, telescopes] at eq
  exact (sub_eq_zero.mp eq.symm).symm

/-- Deleting a path edge splits the actual endpoint graph. An independent
component shift preserves every surviving triple if its endpoints have the
same component number. It distinguishes the two previously equal endpoints. -/
theorem separate_by_cut {A B C G : Type*} [AddCommGroup G]
    (la : A → G) (lb : B → G) (lc : C → G) (left : A → ℤ) (right : B → ℤ)
    (E : Set (A × B × C))
    (valid : ∀ e ∈ E, la e.1 + lb e.2.1 = lc e.2.2)
    (cut : ∀ e ∈ E, left e.1 = right e.2.1) (x y : A) (diff : left x ≠ left y) :
    (∀ e ∈ E, (la e.1, left e.1) + (lb e.2.1, -right e.2.1) = (lc e.2.2, 0)) ∧
      (la x, left x) ≠ (la y, left y) := by
  constructor
  · intro e he
    apply Prod.ext
    · exact valid e he
    · change left e.1 + -right e.2.1 = 0
      rw [cut e he, add_neg_cancel]
  · exact fun eq => diff (congrArg Prod.snd eq)

/-- For a maximizing box, diagonal subboxes of a projected cut can
account for only this much mass. The bound works simultaneously whichever
two roles define the cut. The two fractional masses are w and 1-w. -/
theorem cut_mass {e inside₁ inside₂ cross w : ℝ} (he : 0 ≤ e)
    (hw : 0 ≤ w) (half : w ≤ 1/2)
    (part : e ≤ inside₁ + inside₂ + cross)
    (ha : inside₁ ≤ e * w ^ (6/5 : ℝ))
    (hb : inside₂ ≤ e * (1-w) ^ (6/5 : ℝ)) :
    (1 - (1/2 : ℝ) ^ (1/5 : ℝ)) * e * w ≤ cross := by
  have power (x : ℝ) (hx : 0 ≤ x) :
      x ^ (6/5 : ℝ) = x * x ^ (1/5 : ℝ) := by
    rw [show (6/5 : ℝ) = 1+1/5 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one]
  have hw' : w ^ (1/5 : ℝ) ≤ (1/2 : ℝ) ^ (1/5 : ℝ) :=
    Real.rpow_le_rpow hw half (by positivity)
  have hc : 0 ≤ 1-w := by linarith
  have hc' : (1-w) ^ (1/5 : ℝ) ≤ 1 := Real.rpow_le_one hc (by linarith) (by positivity)
  rw [power w hw] at ha
  rw [power _ hc] at hb
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' hw) he
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc' hc) he
  linarith only [part, ha, hb, h₁, h₂]

/-- The positive colors of a four-cycle are disjoint from its negative
colors. Evaluating the boundary on their indicator gives twice the
circulation, which cannot equal a unit transfer. -/
theorem four_cycle_no_unit (k : ℤ) (src dst : Bool) (hk : k ≠ 0) :
    2 * k ≠ (if src then (1 : ℤ) else 0) - (if dst then 1 else 0) := by
  cases src <;> cases dst <;> simp <;> omega

/-- The original-scale edge budget for a box optimizing E^5/(abc)^3.
The assumption E^3 ≤ (abc)^2 follows from the three matching bounds.
No real fractional powers are needed to obtain the beta^10 constant. -/
theorem retained_edges (e n volume β : ℝ) (he : 0 < e) (hn : 0 ≤ n) (hb : 0 ≤ β)
    (packing : e^3 ≤ volume^2) (hv : 0 ≤ volume)
    (score : (β^5*n) * volume^3 ≤ e^5) : β^10*n^2 ≤ e := by
  have score2 := pow_le_pow_left₀ (by positivity : 0 ≤ (β^5*n)*volume^3) score 2
  have pack3 := pow_le_pow_left₀ (by positivity : 0 ≤ e^3) packing 3
  have scaled := mul_le_mul_of_nonneg_left pack3 (by positivity : 0 ≤ β^10*n^2)
  have total : (β^10*n^2) * e^9 ≤ e * e^9 := by
    calc
      _ = (β^10*n^2) * (e^3)^3 := by ring
      _ ≤ (β^10*n^2) * (volume^2)^3 := scaled
      _ = ((β^5*n)*volume^3)^2 := by ring
      _ ≤ (e^5)^2 := score2
      _ = _ := by ring
  exact le_of_mul_le_mul_right total (by positivity)

/-- Count lost original crossing edges when deleting whole triples incident
to faults. This also counts a deleted mark in the unprojected third role. -/
theorem fault_budget {E V : Type*} [DecidableEq V] (cross : Finset E)
    (marks : E → Finset V) (side faults : Finset V)
    (endpoint : ∀ e ∈ cross, ∃ x ∈ side, x ∈ marks e)
    (linear : ∀ x ∈ side, ∀ d ∈ faults,
      (cross.filter (fun e => x ∈ marks e ∧ d ∈ marks e)).card ≤ 1) :
    cross.card ≤ (cross.filter (fun e => Disjoint (marks e) faults)).card +
      side.card * faults.card := by
  classical
  let live := cross.filter (fun e => Disjoint (marks e) faults)
  let bins := fun v : V × V => cross.filter (fun e => v.1 ∈ marks e ∧ v.2 ∈ marks e)
  let pairs := side ×ˢ faults
  have cover : cross ⊆ live ∪ pairs.biUnion bins := by
    intro e he
    by_cases ok : Disjoint (marks e) faults
    · exact mem_union_left _ (mem_filter.mpr ⟨he, ok⟩)
    obtain ⟨d, hd, hf⟩ := not_disjoint_iff.mp ok
    obtain ⟨x, hx, hm⟩ := endpoint e he
    exact mem_union_right _ (mem_biUnion.mpr ⟨(x,d), mem_product.mpr ⟨hx,hf⟩,
      mem_filter.mpr ⟨he,hm,hd⟩⟩)
  have cost : (pairs.biUnion bins).card ≤ side.card * faults.card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _v ∈ pairs, 1 := sum_le_sum (fun v hv =>
        linear v.1 (mem_product.mp hv).1 v.2 (mem_product.mp hv).2)
      _ = _ := by simp [pairs]
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left cost _))

/-- A balanced even polygon imposes no hidden additional pin relation:
any pin labels satisfying its signed sum extend to its private corners. -/
theorem extend_polygon {G : Type*} [AddCommGroup G] (n : ℕ) (p q : ℕ → G)
    (balance : ∑ i ∈ range n, p i = ∑ i ∈ range n, q i) :
    ∃ a b : ℕ → G, a 0 = a n ∧ ∀ i < n,
      a i + b i = p i ∧ a (i+1) + b i = q i := by
  let a (j : ℕ) := ∑ i ∈ range j, (q i - p i)
  refine ⟨a, fun i => p i - a i, ?_, ?_⟩
  · simp [a, sum_sub_distrib, balance]
  · intro i _
    constructor
    · change a i + (p i - a i) = p i
      rw [add_comm, sub_add_cancel]
    · change (∑ j ∈ range (i+1), (q j - p j)) + (p i - a i) = q i
      rw [sum_range_succ]
      change (a i + (q i - p i)) + (p i - a i) = q i
      abel

#print axioms extend_polygon
#print axioms fault_budget
#print axioms collision_iff
#print axioms retained_edges
#print axioms four_cycle_no_unit
#print axioms boundary_forces
#print axioms path_collision
#print axioms separate_by_cut
#print axioms cut_mass
end CollisionCertificates

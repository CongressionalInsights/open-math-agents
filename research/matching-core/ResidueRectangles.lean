import Mathlib

/-! A complete bipartite subtable of the quadratic-residue sum graph over an
odd finite field has area at most the field size. -/
namespace MatchingCore
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem character_gram (odd : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, quadraticChar F (x+a) * quadraticChar F (x+b) =
      (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  classical
  by_cases same : a = b
  · subst b
    have sq (x : F) : quadraticChar F (x+a) * quadraticChar F (x+a) =
        1 - (if x = -a then 1 else 0) := by
      by_cases h : x = -a
      · simp [h]
      · simpa [h,pow_two] using quadraticChar_sq_one (show x+a ≠ 0 by intro he; apply h; linear_combination he)
    simp_rw [sq]
    simp [sum_sub_distrib]
  · let perm := (((Equiv.addRight b).trans (Equiv.inv F)).trans
        (Equiv.mulLeft₀ (a-b) (sub_ne_zero.mpr same))).trans (Equiv.addLeft 1)
    have iden (x : F) : quadraticChar F (x+a) * quadraticChar F (x+b) =
        quadraticChar F (perm x) - (if x = -b then 1 else 0) := by
      change _ = quadraticChar F (1+(a-b)*(x+b)⁻¹) - _
      by_cases h : x = -b
      · simp [h]
      · have nz : x+b ≠ 0 := by intro hx; apply h; linear_combination hx
        have eq : (1+(a-b)*(x+b)⁻¹)*(x+b)^2 = (x+a)*(x+b) := by field_simp; ring
        have cv := congrArg (quadraticChar F) eq
        simpa only [map_mul,map_pow,quadraticChar_sq_one nz,mul_one,if_neg h,sub_zero] using cv.symm
    simp_rw [iden]
    rw [sum_sub_distrib,perm.sum_comp,quadraticChar_sum_zero odd]
    simp [same]

theorem residue_rectangle (odd : ringChar F ≠ 2) (U V : Finset F)
    (all : ∀ u ∈ U, ∀ v ∈ V, quadraticChar F (u+v) = 1) :
    U.card * V.card ≤ Fintype.card F := by
  classical
  let f (x : F) := ∑ v ∈ V, quadraticChar F (x+v)
  have expand (x : F) : f x ^ 2 = ∑ v ∈ V, ∑ w ∈ V,
      quadraticChar F (x+v)*quadraticChar F (x+w) := by
    simp only [f,pow_two,sum_mul,mul_sum]
    exact sum_comm
  have bound : ∑ x : F, f x ^ 2 ≤ V.card * (Fintype.card F : ℤ) := by
    simp_rw [expand]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset F)) (t := V),character_gram odd]
    apply le_trans (sum_le_sum fun v _ => sum_le_sum fun w _ =>
      sub_le_self (if v = w then (Fintype.card F : ℤ) else 0) (by decide : (0:ℤ) ≤ 1))
    simp
  have atU : ∑ x ∈ U, f x^2 = (U.card : ℤ)*V.card^2 := by
    have val (x : F) (hx : x ∈ U) : f x = (V.card : ℤ) := by
      calc
        _ = ∑ _v ∈ V, (1:ℤ) := sum_congr rfl (fun v hv => all x hx v hv)
        _ = _ := by simp
    rw [sum_congr rfl (g := fun _ => (V.card : ℤ)^2) (fun x hx => by rw [val x hx])]
    simp
  have hs := (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun i _ _ => sq_nonneg (f i))).trans bound
  rw [atU] at hs
  by_cases em : V.Nonempty
  · have pos : (0:ℤ) < V.card := by exact_mod_cast em.card_pos
    have h : ((U.card : ℤ)*V.card)*V.card ≤ (Fintype.card F : ℤ)*V.card := by
      simpa only [pow_two,mul_assoc,mul_comm (Fintype.card F : ℤ)] using hs
    exact_mod_cast (le_of_mul_le_mul_right h pos)
  · simp [not_nonempty_iff_eq_empty.mp em]

/-- The degree of every nonzero square index when minus one is a square. -/
theorem residue_degree (odd : ringChar F ≠ 2) (neg : quadraticChar F (-1) = 1)
    (a : F) (ha : quadraticChar F a = 1) :
    4 * (((univ : Finset F).filter fun x =>
      quadraticChar F x = 1 ∧ quadraticChar F (x+a) = 1).card : ℤ) =
      Fintype.card F - 5 := by
  classical
  have nz : a ≠ 0 := by intro h; simp [h] at ha
  have hneg : quadraticChar F (-a) = 1 := by
    rw [← neg_one_mul a,map_mul,neg,ha,mul_one]
  let good (x : F) := quadraticChar F x = 1 ∧ quadraticChar F (x+a) = 1
  let weight (x : F) := (1+quadraticChar F x)*(1+quadraticChar F (x+a))
  have pointwise (x : F) : weight x = (if good x then 4 else 0) +
      (if x = 0 then 2 else 0) + (if x = -a then 2 else 0) := by
    by_cases h0 : x = 0
    · subst x
      have hne : (0:F) ≠ -a := by simpa using nz
      simp only [weight,good,quadraticChar_zero,zero_add,ha,if_neg hne]
      norm_num
    by_cases hh : x = -a
    · subst x
      simp only [weight,good,hneg,neg_add_cancel,quadraticChar_zero,zero_ne_one,and_false,
        if_false,if_true,h0]
      norm_num
    have nx : x+a ≠ 0 := by intro h; apply hh; linear_combination h
    rcases quadraticChar_dichotomy h0 with hx | hx <;>
      rcases quadraticChar_dichotomy nx with hy | hy <;>
      (simp only [weight,good,hx,hy,if_neg h0,if_neg hh]; norm_num)
  have total : ∑ x : F, weight x = Fintype.card F - (1 : ℤ) := by
    have corr := character_gram odd 0 a
    simp only [add_zero,if_neg (Ne.symm nz),zero_sub] at corr
    have sh : (∑ x : F, quadraticChar F (x+a)) = 0 :=
      (Equiv.sum_comp (Equiv.addRight a) (quadraticChar F)).trans (quadraticChar_sum_zero odd)
    simp only [weight,add_mul,mul_add,one_mul,mul_one,sum_add_distrib,sh,quadraticChar_sum_zero odd,corr]
    simp [sub_eq_add_neg]
  simp_rw [pointwise] at total
  rw [sum_add_distrib,sum_add_distrib] at total
  have w : (∑ x : F, if good x then (4:ℤ) else 0) =
      ((univ.filter good).card : ℤ)*4 := by rw [← sum_filter]; simp
  rw [w] at total
  simp only [sum_ite_eq',mem_univ,if_true] at total
  change 4*((univ.filter good).card : ℤ) = _
  linarith

end MatchingCore
#print axioms MatchingCore.residue_rectangle
#print axioms MatchingCore.residue_degree

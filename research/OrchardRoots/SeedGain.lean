import RayProgress

/-!
# A point beyond the next reconstruction step gives linear progress
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four)
open History (Trio)
variable {S : Finset ℝ²} {T U : Finset Sweep.Line} {l r : Sweep.Line}
  {x z q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {L : Sweep.Line → Sweep.Line}
  {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line}
variable {g' : ℝ² → ℝ²} {L' : Sweep.Line → Sweep.Line} {p a b : ℝ²} {C : ℕ}
variable {A B D : Finset ℝ²} {i j : ℕ}

lemma unlit_count (sub : ∀ l ∈ T, l ∈ four S) (all : T.image q ⊆ A)
    (ab : rise S T q A ⊆ B) (late : p ∉ rise S T q A) (sel : p ∈ B) :
    ((star T p).filter (fun l => ¬lit q A l)).card ≤
      (S.filter (fun a => level T q A a < level T q B a)).card := by
  choose! f m on ne np using fun l hl => third_point (sub l hl) p (q l)
  apply card_le_card_of_injOn f
  · intro l h
    obtain ⟨t,no⟩ := mem_filter.mp h
    obtain ⟨hl,pl⟩ := mem_filter.mp t
    have nq : p ≠ q l := fun e => late (inc_rise _ _ _ _ (all (e ▸ mem_image_of_mem _ hl)))
    exact mem_filter.mpr ⟨m l hl,increase ab hl no ⟨p,sel,pl,nq⟩ (m l hl) (on l hl) (np l hl)⟩
  intro i hi j hj eq
  obtain ⟨it,pi⟩ := mem_filter.mp (mem_filter.mp hi).1
  obtain ⟨jt,pj⟩ := mem_filter.mp (mem_filter.mp hj).1
  exact (line_through (sub _ it) (on i it) pi (ne _ it)).symm.trans
    (line_through (sub _ jt) (eq.symm ▸ on j jt) pj (ne _ it))

lemma seed_gain (sub : ∀ l ∈ T, l ∈ four S) (busy : Busy S T C) (big : 2*C ≤ S.card)
    (all : T.image q ⊆ A) (ab : rise S T q A ⊆ B) (ps : p ∈ S)
    (late : p ∉ rise S T q A) (sel : p ∈ B) :
    S.card + 2*C*score S T q A ≤ 2*C*score S T q B := by
  have top : (rays T q A p).card ≤ 1 := by
    by_contra! more
    exact late (mem_union_right _ (mem_filter.mpr ⟨ps,more⟩))
  let F := (star T p).filter (fun l => ¬lit q A l)
  have cost : (star T p).card ≤ 1+F.card :=
    (card_filter_add_card_filter_not (lit q A) (s := star T p)).symm.le.trans
      (Nat.add_le_add_right top _)
  have grow : score S T q A + F.card ≤ score S T q B :=
    (Nat.add_le_add_left (unlit_count sub all ab late sel) _).trans
      (score_steps ((inc_rise ..).trans ab))
  have t := (busy p ps).trans (Nat.mul_le_mul_left _ cost)
  have l := Nat.mul_le_mul_left (2*C) grow
  rw [mul_add,mul_one] at t
  rw [mul_add,mul_assoc 2 C F.card] at l
  omega

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.seed_gain

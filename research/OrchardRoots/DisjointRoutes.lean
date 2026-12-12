import SecondUse

/-!
# Simultaneous recovery using pairwise disjoint point inputs and line IDs
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

open MvPolynomial
variable {F : Model r} {w : Fin r → ℚ} {c d : Line → Bool} {a : Finset ℝ²}

variable {I : Type} {A : Finset I}

structure Selected (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m : ℕ)
    (F : Model r) (w : Fin r → ℚ) (A : Finset I) (avoid : Finset ℝ²)
    (q : I → ℝ²) (b : I → Bool) (e : I → Record) : Prop where
  valid : ∀ i ∈ A, Valid S T v m F w (b i) (q i) (e i)
  clean : ∀ i ∈ A, Disjoint (used S (q i) (e i)) avoid
  pts : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (used S (q i) (e i)) (used S (q j) (e j))
  lines : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (ids (e i)) (ids (e j))

theorem choose_disjoint (sub : ∀ l ∈ T, l ∈ four S) (q : I → ℝ²) (b : I → Bool)
    (big : C*B < S.card) (avoid : Finset ℝ²)
    (n : avoid.card + 4*r*A.card ≤ B) (ok : ∀ i ∈ A, Ready S T v m C B F w (q i)) :
    ∃ e, Selected S T v m F w A avoid q b e := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => default,⟨by simp, by simp, by simp, by simp⟩⟩
  | @insert i A ni ih =>
    rw [card_insert_of_notMem ni,mul_add,mul_one] at n
    obtain ⟨t,p⟩ := ih (by omega) (fun j h => ok j (mem_insert_of_mem h))
    let D := avoid ∪ A.biUnion fun j => footprint S (t j)
    have k : D.card ≤ B := by
      have h := sum_le_sum (fun j hj => (p.valid j hj).footprint_bound sub)
      rw [sum_const,smul_eq_mul,mul_comm] at h
      refine (card_union_le ..).trans ((Nat.add_le_add_left (card_biUnion_le.trans h) _).trans ?_)
      omega
    obtain ⟨a,u,d⟩ := new_record sub (ok i (mem_insert_self ..)) big D k (b i)
    have dis (j) (hj : j ∈ A) : Disjoint (used S (q i) a) (footprint S (t j)) :=
      d.mono_right (fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨j,hj,h⟩))
    let e := Function.update t i a
    have eq : e i = a := Function.update_self ..
    have prev (j) (hj : j ∈ A) : e j = t j :=
      Function.update_of_ne (fun h : j = i => ni (h ▸ hj)) ..
    refine ⟨e,⟨?_,?_,?_,?_⟩⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rw [eq];exact u
      rw [prev j h];exact p.valid j h
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rw [eq];exact d.mono_right subset_union_left
      rw [prev j h];exact p.clean j h
    · intro j hj l hl jl
      rcases mem_insert.mp hj with rfl|h <;> rcases mem_insert.mp hl with rfl|f
      · exact (jl rfl).elim
      · rw [eq,prev l f]
        exact (dis l f).mono_right (used_subset (p.valid l f))
      · rw [prev j h,eq]
        exact ((dis j h).mono_right (used_subset (p.valid j h))).symm
      rw [prev j h,prev l f];exact p.pts j h l f jl
    intro j hj l hl jl
    rcases mem_insert.mp hj with rfl|h <;> rcases mem_insert.mp hl with rfl|f
    · exact (jl rfl).elim
    · rw [eq,prev l f];exact id_disjoint u (dis l f)
    · rw [prev j h,eq];exact (id_disjoint u (dis j h)).symm
    rw [prev j h,prev l f];exact p.lines j h l f jl

end
end OrchardRoots.History

#print axioms OrchardRoots.History.choose_disjoint

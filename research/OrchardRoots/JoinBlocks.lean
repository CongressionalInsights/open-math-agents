import SharedControl

/-!
# A single tuple from four local blocks lists the new intersection and every label in the blocks
-/

namespace OrchardRoots.Recover
open Finset Motion Balance Freeze Shift Track
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)

variable {S B Y W A Z : Finset ℝ²} {T U V : Finset Sweep.Line} {l k : Sweep.Line}
  {C m M r h : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ} {p x z : ℝ²} {g : ℝ² → ℝ²}

variable {t : Fin 4 → ℝ²} {i : Fin 4}

variable {J I : Type} {R : ℝ² → Finset ℝ²}

def assembled (F : Fin 4 → Finset ℝ²) := univ.biUnion F

lemma assembled_contains (F : Fin 4 → Finset ℝ²) (i) : F i ⊆ assembled F :=
  fun _ e => mem_biUnion.mpr ⟨i,mem_univ _,e⟩

lemma assembled_size {F : Fin 4 → Finset ℝ²} (size : ∀ i, (F i).card ≤ 13*m) :
    (assembled F).card ≤ 52*m := by
  exact card_biUnion_le.trans ((sum_le_sum (fun i _ => size i)).trans (by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact le_of_eq (by ring)))

def Group (S A : Finset ℝ²) (T : Finset Sweep.Line) (h m : ℕ) (p : ℝ²) : Prop :=
  ∃ t, Joint T t p ∧ ∃ F : Fin 4 → Finset ℝ², A = assembled F ∧
    ∀ i, t i ≠ p ∧ t i ∈ F i ∧ ∃ l U, Core S T h m l (F i) U

def Recovery (S Y A : Finset ℝ²) (T : Finset Sweep.Line) (D : Tests (Fin r))
    (h m : ℕ) (p : ℝ²) :=
  Group S A T h m p ∧ A.card ≤ 52*m ∧ A ⊆ S ∧
    ∃ a : Fin r → ℝ, From (Y ∩ A) a ∧
      contains D a (chart p) ∧ ∀ x ∈ A, contains D a (chart x)

lemma combine (sub : ∀ l ∈ T, l ∈ four S)
    {F : Fin 4 → Finset ℝ²} (size : ∀ i, (F i).card ≤ 13*m)
    (joint : Joint T t p) (tb : ∀ i, t i ∈ F i)
    {D : Tests (Fin (4*r))} (d : AllRules D (52*m+1))
    (haveAll : ∀ i, ∃ b : Fin r → ℝ, From (Y ∩ F i) b ∧ ∃ R, Control (F i) b R) :
    ∃ a : Fin (4*r) → ℝ, From (Y ∩ assembled F) a ∧
      contains D a (chart p) ∧ ∀ x ∈ assembled F, contains D a (chart x) := by
  choose b read ctl using haveAll
  let B := insert p (assembled F)
  let e : (Fin 4 × Fin r) ≃ Fin (4*r) := finProdFinEquiv
  let a : Fin (4*r) → ℝ := fun k => b (e.symm k).1 (e.symm k).2
  have inc (i j) : ∃ k, a k = b i j := ⟨e (i,j),by simp [a]⟩
  have s : assembled F ⊆ B := subset_insert ..
  have mb : B.card ≤ 52*m+1 := (card_insert_le ..).trans
    (Nat.add_le_add_right (assembled_size size) 1)
  have all := shared_control (A := assembled F)
    (fun i => (assembled_contains F i).trans s)
    (fun _ h => by obtain ⟨i,_,t⟩ := mem_biUnion.mp h; exact ⟨i,t⟩) ctl inc
  refine ⟨a,?_,list_joint d mb s (mem_insert_self ..)
    (fun i => assembled_contains F i (tb i)) sub joint a all⟩
  intro k
  obtain ⟨v,m,c,t⟩ := read (e.symm k).1 (e.symm k).2
  exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp m).1,assembled_contains F _ (mem_inter.mp m).2⟩,c,t⟩

lemma core_free (mp : 0 < m) (core : Core S (T.filter (Sweep.free W)) h m l B U) :
    B ⊆ S \ W := by
  intro x hx
  have ne : 0 < (U.filter fun j => x ∈ j).card := by
    by_contra! v
    have e := core.busy x hx
    rw [Nat.eq_zero_of_le_zero v,mul_zero] at e
    omega
  obtain ⟨j,hj⟩ := card_pos.mp ne
  obtain ⟨ju,xj⟩ := mem_filter.mp hj
  exact mem_sdiff.mpr ⟨core.sample hx,fun h => (mem_filter.mp (core.sub ju)).2 x h xj⟩

end
end OrchardRoots.Recover

#print axioms OrchardRoots.Recover.combine
#print axioms OrchardRoots.Recover.core_free

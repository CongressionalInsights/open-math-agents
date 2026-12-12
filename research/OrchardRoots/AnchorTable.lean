import Endpoint

/-!
# Putting the base of a cube in a designated slot of the join table
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

open Energy (Aligned Key lineOf transfer slots slot_some slot_none Planar)

variable {A : Finset P} {L : Latin} {k m : ℕ} {F : Finset Key} {S : Finset Triple}

lemma choose_slots (h : F.card = m) :
    ∃ f : Fin (m+1) → Option Key, f 0 = none ∧ Function.Injective f ∧ ∀ i, f i ∈ slots F := by
  obtain ⟨e⟩ : Nonempty (Fin m ↪ ↥F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h.ge)
  let g := fun i => some (e i).val
  let f := push none g
  refine ⟨f,rfl,?_,?_⟩
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · simp only [f,push_head,push_tail,g,reduceCtorEq] at h
    · simp only [f,push_head,push_tail,g,reduceCtorEq] at h
    simp only [f,push_tail,g,Option.some.injEq] at h
    exact congrArg Fin.succ (e.injective (Subtype.ext h))
  intro i
  cases i using Fin.cases with
  | zero => exact slot_none _
  | succ i => rw [show f i.succ = g i from push_tail ..]; exact slot_some (e i).property

lemma distinct_fan {x y z : P} (a : x ≠ y) (b : z ≠ y)
    (e : line[ℝ,x,y] ≠ line[ℝ,z,y]) : wedge (x-y) (z-y) ≠ 0 := by
  intro h
  have w : wedge (x-z) (y-z) = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at h ⊢
    linear_combination -h
  obtain ⟨t,ht⟩ := det_line a w
  have hz : z ∈ line[ℝ,x,y] := ht.symm ▸ affine_mem x y t
  exact e (affineSpan_pair_eq_of_mem_of_mem_of_ne hz (right_mem_affineSpan_pair ..) b).symm

lemma aligned_table (h : Planar A k L) (p : Aligned L S F) (n : F.card = m) :
    ∃ (x z : Triple → Fin (m+1) → P) (y : Triple → P) (s : Triple → Fin (m+1) → ℝ),
      Table A S x z y s ∧ ∀ t, x t 0 = t.1 := by
  obtain ⟨f,zero,inj,mem⟩ := choose_slots n
  let row := fun (t : Triple) i => transfer L (f i) t
  let x := fun t i => (row t i).1
  let y := fun (t : Triple) => t.2.1
  let z := fun t i => (row t i).2.2
  have base (t : Triple) : row t 0 = t := by simp only [row,zero,transfer]
  have mid (t : Triple) (ht : t ∈ S) (i : Fin (m+1)) : (row t i).2.1 = y t := by
    unfold row
    cases e : f i with
    | none => rfl
    | some u =>
      have hu : u ∈ F := by simpa [e,slots] using mem i
      exact (L.dest_spec (p.usable _ ht _ hu)).2.2.1.symm
  have data (t : Triple) (ht : t ∈ S) (i : Fin (m+1)) :
      x t i ∈ A ∧ z t i ∈ A ∧ y t ∈ A ∧ x t i ≠ y t ∧ z t i ≠ y t ∧
      y t ∈ line[ℝ,z t i,x t i] := by
    have r : (x t i,y t,z t i) ∈ L.T := by
      rw [← mid t ht i]
      exact p.valid (mem i) ht
    obtain ⟨a,b,c⟩ := valid_all h r
    have d := (h.valid _ r).1
    have neq : z t i ≠ x t i := d.ne (show (2:Fin 3) ≠ 0 by decide)
    have eq : line[ℝ,z t i,x t i] = line[ℝ,x t i,y t] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (h.col _ r) (left_mem_affineSpan_pair ..) neq
    exact ⟨a,c,b,d.ne (show (0:Fin 3) ≠ 1 by decide),d.ne (show (2:Fin 3) ≠ 1 by decide),
      by rw [eq]; exact right_mem_affineSpan_pair ..⟩
  have coef (t : Triple) (ht : t ∈ S) (i : Fin (m+1)) :
      ∃ s : ℝ, s ≠ 0 ∧ 1-s ≠ 0 ∧ x t i-y t = (1-s) • (x t i-z t i) ∧
        z t i-y t = (-s) • (x t i-z t i) := by
    obtain ⟨_,_,_,a,b,c⟩ := data t ht i
    exact coefficient a b c
  choose! s hs using coef
  have both (t : Triple) (ht : t ∈ S) (u : Triple) (hu : u ∈ S) (i : Fin (m+1)) :
      (x t i = x u i ↔ t.1 = u.1) ∧ (z t i = z u i ↔ t.2.2 = u.2.2) := by
    unfold x z row
    cases e : f i with
    | none => exact ⟨Iff.rfl,Iff.rfl⟩
    | some a =>
      have ha : a ∈ F := by simpa [e,slots] using mem i
      obtain ⟨a,_,c⟩ := L.aligned (p.usable _ ht _ ha) (p.usable _ hu _ ha)
      exact ⟨a,c⟩
  refine ⟨x,z,y,s,⟨fun t h i => (data t h i).1,fun t h i => (data t h i).2.1,
    fun t h => (data t h 0).2.2.1,?_,?_,?_,?_,?_⟩,fun t => congrArg Prod.fst (base t)⟩
  · intro t ht
    refine ⟨fun i => (hs _ ht i).2.2,fun i => (hs _ ht i).1,fun i => (hs _ ht i).2.1,?_⟩
    intro i j ij
    apply distinct_fan (data t ht i).2.2.2.1 (data t ht j).2.2.2.1
    intro eq
    apply ij
    apply inj
    apply p.distinct ht (mem i) (mem j)
    change lineOf (row t i) = lineOf (row t j)
    rw [lineOf,lineOf,mid t ht i,mid t ht j]
    exact eq
  · intro t ht u hu i e
    exact funext fun j => (both t ht u hu j).1.mpr ((both t ht u hu i).1.mp e)
  · intro t ht u hu i e
    exact funext fun j => (both t ht u hu j).2.mpr ((both t ht u hu i).2.mp e)
  · intro t ht u hu ex ez
    have a := (both t ht u hu 0).1.mp (congrFun ex 0)
    have b := (both t ht u hu 0).2.mp (congrFun ez 0)
    exact Prod.ext a (Prod.ext (L.xz _ _ _ _ (a ▸ b ▸ (show (t.1,t.2.1,t.2.2) ∈ L.T
      from p.sub ht)) (p.sub hu)) b)
  intro t ht u hu ex ey
  have a := (both t ht u hu 0).1.mp (congrFun ex 0)
  change t.2.1 = u.2.1 at ey
  exact Prod.ext a (Prod.ext ey (L.xy _ _ _ _ (a ▸ ey ▸ (show (t.1,t.2.1,t.2.2) ∈ L.T
    from p.sub ht)) (p.sub hu)))

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.aligned_table

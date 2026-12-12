import FourShadow

/-!
# Recover two original rows and the four connecting rows without changing roles
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} {T U : Finset ι} {m C K : ℕ} {j i : Fin 4}
    {r s l k : ι} {f : ι → Fin 4 → α} {a b c d : Fin 4 × α}

def Link (T : Finset ι) (f : ι → Fin 4 → α) (r s : ι) :=
  ∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val → ∃ l ∈ T, f l i = f r i ∧ f l j = f s j

def face (f : ι → Fin 4 → α) (r s : ι) (i : Fin 4) : Fin 4 × α :=
  if i.val < 2 then (i,f r i) else (i,f s i)

def labels (f : ι → Fin 4 → α) (r s : ι) := univ.image (face f r s)

lemma pairs (q : Complete (graph T f) a b c d) {i j : Fin 4} (n : i ≠ j) :
    (graph T f).Adj (![a,b,c,d] i) (![a,b,c,d] j) := by
  obtain ⟨p,e,g,h,v,w⟩ := q
  fin_cases i <;> fin_cases j <;>
    first | exact (n rfl).elim | exact p | exact p.symm | exact e | exact e.symm | exact g |
      exact g.symm | exact h | exact h.symm | exact v | exact v.symm | exact w | exact w.symm

lemma unshuffle (q : Complete (graph T f) a b c d) :
    ∃ r ∈ T, ∃ s ∈ T, Link T f r s ∧ a ∈ labels f r s ∧ b ∈ labels f r s ∧
      c ∈ labels f r s ∧ d ∈ labels f r s := by
  let g := ![a,b,c,d]
  let P := fun i => (g i).1
  have inj : Function.Injective P := by
    intro i j f
    exact Classical.byContradiction fun u => (pairs q u).1 f
  obtain ⟨v,hv⟩ := Function.surjective_iff_hasRightInverse.mp (Finite.surjective_of_injective inj)
  have connect (i j) (n : i ≠ j) :
      ∃ r ∈ T, f r i = (g (v i)).2 ∧ f r j = (g (v j)).2 := by
    have ne : v i ≠ v j := fun m => n ((hv i).symm.trans ((congrArg P m).trans (hv j)))
    obtain ⟨r,k,l,e⟩ := (pairs q ne).2
    exact ⟨r,k,(congrArg (f r) (hv i).symm).trans l,(congrArg (f r) (hv j).symm).trans e⟩
  obtain ⟨r,k,r₀,r₁⟩ := connect 0 1 (by decide)
  obtain ⟨s,l,s₂,s₃⟩ := connect 2 3 (by decide)
  have x (i : Fin 4) (p : i.val < 2) : f r i = (g (v i)).2 := by
    fin_cases i <;> first | exact r₀ | exact r₁ | exfalso;exact (by decide : ¬_) p
  have y (i : Fin 4) (p : 2 ≤ i.val) : f s i = (g (v i)).2 := by
    fin_cases i <;> first | exact s₂ | exact s₃ | exfalso;exact (by decide : ¬_) p
  have cover (i : Fin 4) : g i ∈ labels f r s := by
    have t : g (v (P i)) = g i := congrArg g (inj (hv (P i)))
    refine mem_image.mpr ⟨P i,mem_univ _,?_⟩
    unfold face
    split
    next h => rw [x _ h,t]
    next h => rw [y _ (le_of_not_gt h),t]
  refine ⟨r,k,s,l,?_,cover 0,cover 1,cover 2,cover 3⟩
  intro i j e z
  obtain ⟨t,u,o,w⟩ := connect i j (by omega)
  exact ⟨t,u,o.trans (x i e).symm,w.trans (y j z).symm⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.pairs
#print axioms OrchardRoots.Frame.unshuffle

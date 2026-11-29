import Mathlib

namespace CarrierConflicts

/-- Read each signed unit transfer at its private positive terminal. -/
theorem independent_transfers {ι V : Type*} [Fintype ι] [DecidableEq V]
    (u v : ι → V) (hu : Function.Injective u) (hd : ∀ i j, u i ≠ v j)
    (z : ι → ℤ)
    (hz : ∀ x : V, ∑ i, z i * ((if x = u i then 1 else 0) -
      (if x = v i then 1 else 0)) = 0) : ∀ i, z i = 0 := by
  classical
  intro j
  have h := hz (u j)
  rw [Finset.sum_eq_single j] at h
  · simpa [hd] using h
  · intro i _ hij
    have hne : u j ≠ u i := fun he => hij (hu he).symm
    simp [hne, hd]
  · simp

section Copies
variable {G : Type*} [AddCommGroup G]

def endpointTag (v : G) (i : ℤ) := (v, i)
def pinTag (v : G) (i : ℤ) := (v, 2*i)

theorem tag_preserves (a b c : G) (i : ℤ) (h : a + b = c) :
    endpointTag a i + endpointTag b i = pinTag c i := by
  apply Prod.ext
  · exact h
  · change i + i = 2*i
    ring

omit [AddCommGroup G] in
theorem pinTag_injective : Function.Injective (fun x : G × ℤ => pinTag x.1 x.2) := by
  intro x y h
  apply Prod.ext
  · have hfst := congrArg (fun p : G × ℤ => p.1) h
    exact hfst
  · have hi : 2*x.2 = 2*y.2 := congrArg Prod.snd h
    omega

end Copies
#print axioms independent_transfers
#print axioms tag_preserves
#print axioms pinTag_injective
end CarrierConflicts

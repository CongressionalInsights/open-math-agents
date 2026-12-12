import ColorSamples

/-!
# Weighted sums over retained subsets of any fixed finite set
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {V U : Finset α} {P : Finset β} {E F : Finset ι}
    {A D : Finset (ι × ι)} {b r k m d n : ℕ} {e j : ι}

def retain (V : Finset α) (z : Fin b) (f : V → Fin b) := V.filter fun x => extend V z f x = z

def keepOn (E : Finset ι) (keys : ι → Finset α) (U : Finset α) :=
  E.filter fun e => keys e ⊆ U

lemma pay_subset (V : Finset α) (z : Fin b) (E : Finset ι) (keys : ι → Finset α)
    (size : ∀ e ∈ E, (keys e).card = k) (sub : ∀ e ∈ E, keys e ⊆ V) :
    b^k * (∑ f : V → Fin b, (keepOn E keys (retain V z f)).card) = b^V.card*E.card := by
  rw [← pay_colors V z E keys (fun _ _ => z) size sub]
  congr 1
  refine sum_congr rfl fun f _ => congrArg Finset.card ?_
  ext e
  simp only [keepOn,mem_filter]
  refine and_congr_right fun i => ?_
  exact ⟨fun p x u => (mem_filter.mp (p u)).2,
    fun p x u => mem_filter.mpr ⟨sub e i u,p x u⟩⟩

lemma paid_vertices (V : Finset α) (z : Fin b) :
    b * (∑ f : V → Fin b, (retain V z f).card) = b^V.card*V.card := by
  let keys := fun x : α => ({x} : Finset α)
  have c := pay_subset (k := 1) V z V keys (by simp [keys]) (by simp [keys])
  rw [pow_one] at c
  rw [← c]
  congr 1
  refine sum_congr rfl fun f _ => congrArg Finset.card ?_
  ext x
  simp [keepOn,keys,retain]

lemma paid_const (V : Finset α) (b n : ℕ) :
    (∑ _ : V → Fin b, n) = b^V.card*n := by
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.pay_subset
#print axioms OrchardRoots.Shore.paid_vertices

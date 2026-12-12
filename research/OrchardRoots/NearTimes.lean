import InsideBand
import WalkBound

/-!
# Every nearby crossing pays at at most eight ranks
-/

namespace OrchardRoots.Band
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Wires)
variable {α : Type} {A B F P Q R S T U V X Y Z : Finset α}
  {a b p q z : α} {k m n d D : ℕ} {𝓕 : Finset (Finset α)}
  {f : Wires α} {s t w r ρ : ℝ} {x y u : ℝ²}

open Zone (Cap Nested Covers)
open Zone.Wires
variable {I : Finset ℝ} {J L : Finset (α × α)}

open Belt (region dist triangle)
variable {i j l c h v : ℕ} {σ τ : ℝ}
variable {B₀ H : Finset ℕ}


def Near (f : Wires α) (A : Finset α) (d : ℕ) (s : ℝ) (p : α) :=
  ∃ r, dist (above f A s p) (f.act A r) ≤ d

def funded (f : Wires α) (A : Finset α) (d i m : ℕ) :=
  (times f A i m).filter fun t => ∃ p ∈ tick f A i m t, Near f A d t p

def owns (f : Wires α) (A : Finset α) (m : ℕ) (i : ℕ) (e : α × α) :=
  let h := (above f A (crossing f e) e.1).card
  i ∈ Ioc h (h+4) ∪ Ioc (h+m) (h+m+4)

lemma few_ranks (f : Wires α) (A : Finset α) (m : ℕ) (e : α × α) (H : Finset ℕ) :
    (H.filter fun i => owns f A m i e).card ≤ 8 := by
  let h := (above f A (crossing f e) e.1).card
  have sub : (H.filter fun i => owns f A m i e) ⊆ Ioc h (h+4) ∪ Ioc (h+m) (h+m+4) :=
    fun _ e => (mem_filter.mp e).2
  refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
  simp

lemma owner (u : Set.InjOn f.speed ↑A) (e : p ∈ tick f A i m t) (eq : f.value p t = f.value q t)
    (n : p ≠ q) (a : q ∈ A) :
    (owns f A m i (p,q) ∧ crossing f (p,q) = t) ∧
    (owns f A m i (q,p) ∧ crossing f (q,p) = t) := by
  have j : p ∈ A := (mem_union.mp e).elim (fun w => (mem_filter.mp w).1)
    (fun w => (mem_filter.mp w).1)
  have b : f.speed p ≠ f.speed q := fun h => n (u j a h)
  have o : i ∈ Ioc (above f A t p).card ((above f A t p).card+4) ∪
      Ioc ((above f A t p).card+m) ((above f A t p).card+m+4) := by
    rcases mem_union.mp e with h|h <;> obtain ⟨_,l,r,_⟩ := mem_filter.mp h
    · exact mem_union_left _ (mem_Ioc.mpr ⟨l,r⟩)
    exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,by omega⟩)
  have same : above f A t q = above f A t p := by unfold above;rw [eq]
  simpa only [owns,crossing,meet_unique b eq,meet_unique b.symm eq.symm,same,and_true,
    and_self] using o

theorem funded_sum (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (H : Finset ℕ) (d m : ℕ) :
    ∑ i ∈ H, (funded f A d i m).card ≤ 40000*A.card*(d+1) := by
  obtain ⟨J,n,w⟩ := Belt.near_corners u c d
  have each (i) (_ : i ∈ H) :
      (funded f A d i m).card ≤ (J.filter (owns f A m i)).card := by
    refine le_trans (card_le_card ?_) (card_image_le (f := crossing f))
    intro t h
    obtain ⟨_,p,e,r,g⟩ := mem_filter.mp h
    have pair : p ∈ A ∧ ∃ q ∈ A, p ≠ q ∧ f.value p t = f.value q t := by
      rcases mem_union.mp e with j|j <;> obtain ⟨a,_,_,b⟩ := mem_filter.mp j <;> exact ⟨a,b⟩
    obtain ⟨a,q,l,b,y⟩ := pair
    have o := owner u e y b l
    rcases w _ a _ l b t r y (g.trans (Nat.le_add_right _ 4)) with z|z
    · exact mem_image.mpr ⟨_,mem_filter.mpr ⟨z,o.1.1⟩,o.1.2⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨z,o.2.1⟩,o.2.2⟩
  have rev : ∑ i ∈ H, (J.filter (owns f A m i)).card =
      ∑ e ∈ J, (H.filter fun i => owns f A m i e).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (owns f A m)
  refine (sum_le_sum each).trans (rev.le.trans ((sum_le_sum
    (fun e _ => few_ranks f A m e H)).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ n).trans_eq (by ring)

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.owner
#print axioms OrchardRoots.Band.funded_sum

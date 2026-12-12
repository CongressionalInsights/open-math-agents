import NearTimes
import BandCell

/-!
# A bound on all rank and time blocks near a reference line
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


def usable (f : Wires α) (A : Finset α) (d i m : ℕ) :=
  (range ((times f A i m).card+1)).filter fun l =>
    ∃ p ∈ A, ∃ t, Near f A d t p ∧ Fits f A i m t p ∧ slot f A i m t = l

lemma active_slot (e : p ∈ A) (w : Near f A d t p) (h : Fits f A i m t p) :
    slot f A i m t ∈ usable f A d i m := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),p,e,t,w,h,rfl⟩
  exact (Nat.div_le_self ..).trans (card_filter_le ..)

lemma near_block (u : Set.InjOn f.speed ↑A) (c : Cap f A 4) (mp : 0 < m)
    (a : Near f A d s p) (v : Fits f A i m s p)
    (e : t ∈ times f A i m)
    (l : epoch (times f A i m) t ≤ epoch (times f A i m) s)
    (b : epoch (times f A i m) s ≤ epoch (times f A i m) t + 2*m) :
    t ∈ funded f A (d+100*m) i m := by
  obtain ⟨q,j⟩ := (mem_filter.mp e).2
  have x := (tick_fits j).close c
  have y := displacement u c l b
  obtain ⟨r,g⟩ := a
  refine mem_filter.mpr ⟨e,q,j,r,?_⟩
  rw [Belt.flip]
  refine (triangle _ (above f A s p) _).trans ((Nat.add_le_add ((Belt.flip ..).le.trans g)
    ((triangle _ (front f A i s) _).trans (Nat.add_le_add (v.close c)
      ((triangle _ (front f A i t) _).trans (Nat.add_le_add y ((Belt.flip ..).le.trans x)))))).trans ?_)
  omega

lemma slot_limit (u : Set.InjOn f.speed ↑A) (c : Cap f A 4) (mp : 0 < m) (d i : ℕ) :
    (usable f A d i m).card*m ≤ (funded f A (d+100*m) i m).card+m := by
  apply bin_count (I := times f A i m) mp
  intro j e
  obtain ⟨_,p,_,t,n,v,b⟩ := mem_filter.mp e
  exact ⟨t,b,fun _ a => near_block u c mp n v a⟩

def ranks (A : Finset α) (m : ℕ) := range (A.card+m+1)

theorem block_count (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (mp : 0 < m) (ma : m ≤ A.card) (md : m ≤ d) :
    (∑ i ∈ ranks A m, (usable f A d i m).card)*m ≤ 4100000*A.card*d := by
  rw [sum_mul]
  refine (sum_le_sum (fun i _ => slot_limit u c mp d i)).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,ranks,card_range]
  have r := funded_sum u c (range (A.card+m+1)) (d+100*m) m
  refine (Nat.add_le_add r le_rfl).trans ?_
  calc
    _ ≤ 40000*A.card*(102*d) + 3*A.card*d := Nat.add_le_add
      (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul (by omega) md)
    _ = 4080003*A.card*d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.active_slot
#print axioms OrchardRoots.Band.near_block
#print axioms OrchardRoots.Band.block_count

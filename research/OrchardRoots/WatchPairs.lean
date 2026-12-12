import OrderSign
import CrossTest

/-!
# Uniform pair cost along one arbitrary short test
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good Wires relative relative_value)
open Broad (seen along along_paint)
open Belt (dist triangle paint spot)
open OrchardRoots.Flow (visible)
open Spacing (join time tie)
open scoped symmDiff

variable {S A B X Y W : Finset ℝ²} {p q a c : ℝ²}
  {h b s t u v w z r : ℝ} {d n m H L R J M K C N : ℕ}
  {P Q : Finset (ℝ² × ℝ²)} {I : Finset ℝ}

def compact (S : Finset ℝ²) (h : ℝ) (d H : ℕ) (X : Finset ℝ²) :=
  (visible S h X (9*d)).card ≤ H*d

def focus (S : Finset ℝ²) (h : ℝ) (d H : ℕ) (Y : Finset ℝ²) :=
  (visible S h Y (5*d) ×ˢ visible S h Y (5*d)).filter fun _ =>
    (visible S h Y (5*d)).card ≤ H*d

lemma visible_mono (e : dist X Y ≤ m) (l : m+d ≤ n) :
    visible S h Y d ⊆ visible S h X n := by
  intro p i
  obtain ⟨j,t,b⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨j,t,(triangle X Y _).trans ((Nat.add_le_add e b).trans l)⟩

lemma focus_size (S : Finset ℝ²) (h : ℝ) (d H : ℕ) (Y : Finset ℝ²) :
    (focus S h d H Y).card ≤ (H*d)^2 := by
  unfold focus
  by_cases k : (visible S h Y (5*d)).card ≤ H*d
  · exact (card_filter_le ..).trans (by rw [card_product,sq]; exact Nat.mul_le_mul k k)
  simp [k]

lemma in_focus (small : compact S h d H X) (e : dist X Y ≤ 4*d)
    (i : p ∈ visible S h X d) (j : q ∈ visible S h X d) :
    (p,q) ∈ focus S h d H Y := by
  have a := visible_mono (S := S) (h := h) (d := 5*d) (n := 9*d) e (by omega)
  have b := visible_mono (S := S) (h := h) (d := d) (n := 5*d) ((Belt.flip ..).le.trans e)
    (by omega)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨b i,b j⟩,(card_le_card a).trans small⟩

def watch (S : Finset ℝ²) (h : ℝ) (d H R : ℕ) (Y : Finset ℝ²) (f : Wires ℝ²) :=
  (S ×ˢ S).filter fun pq => ∃ X, compact S h d H X ∧
    pq.1 ∈ visible S h X d ∧ pq.2 ∈ visible S h X d ∧
    dist X Y ≤ 10*R ∧ ∃ z, dist X (f.act S z) ≤ 3*d

lemma watch_size (S Y : Finset ℝ²) (h : ℝ) (f : Wires ℝ²) (H : ℕ)
    (dp : 0 < d) (le : d ≤ R) :
    (watch S h d H R Y f).card ≤ 53*R*d*H^2 := by
  obtain ⟨I,b,e⟩ := short_cover f S Y (13*R) dp
  have sub : watch S h d H R Y f ⊆ I.biUnion fun s => focus S h d H (f.act S s) := by
    rintro ⟨p,q⟩ i
    obtain ⟨_,X,c,k,j,w,t,g⟩ := mem_filter.mp i
    have z : dist (f.act S t) Y ≤ 13*R :=
      (triangle _ X _).trans ((Nat.add_le_add ((Belt.flip ..).le.trans g) w).trans (by omega))
    obtain ⟨s,l,r⟩ := e t z
    exact mem_biUnion.mpr ⟨s,l,in_focus c
      ((triangle _ _ _).trans ((Nat.add_le_add g r).trans (by omega))) k j⟩
  have sz : I.card*d ≤ 53*R := by omega
  refine ((card_le_card sub).trans (card_biUnion_le_card_mul _ _ ((H*d)^2)
    fun _ _ => focus_size ..)).trans ?_
  calc
    _ = I.card*d*d*H^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sz)

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.visible_mono
#print axioms OrchardRoots.Glass.focus_size
#print axioms OrchardRoots.Glass.in_focus
#print axioms OrchardRoots.Glass.watch_size

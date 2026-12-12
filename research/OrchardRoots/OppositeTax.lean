import UnblockedEdges

/-!
# Separation and arbitrary point exclusions for opposite lines
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good)
open History (Ordered Marked)
open OrchardRoots.Flow (code view partners)
open Belt (dist triangle)
open Track (supports)
open Shift (Tests)
open Recover (length)
open scoped EuclideanGeometry symmDiff

variable {S A B W : Finset ℝ²} {T U V G I : Finset Line} {l k j : Line}
    {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
    {E F : Finset (Line × Line)} {H K L J M C d r N m n : ℕ}
    {D : Tests (Fin (length M))}
open History (position Trio)
open Broad (Conflict collisions)
open Gap (Earlier index)
open Glass (rows)
open OrchardRoots.Flow (neighbors affected)
open Spacing (Distinct Spread)
variable {a p q : ℝ²} {i j b : Fin 4} {P Z : Finset (ℝ² × ℝ²)} {L₀ : ℕ}

def blocked (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (d r : ℕ) (P : Finset (ℝ² × ℝ²)) :=
  Spacing.alerts S T h v y (2*d) r ∪ affected S T h v y (2*d) (rows S (P ∪ S.diag))

def ratio (K : ℕ) := 1680480*K

lemma blocked_cost (kp : 0 < K) (rp : 0 < r) (lo : ratio K*r ≤ d)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (g : Good S h) (o : Ordered S T h v)
    (mark : Marked S T y) (sub : ∀ l ∈ T, l ∈ four S) :
    2*K*(Spacing.alerts S T h v y (2*d) r).card ≤ S.card^2*d^2 := by
  have l : r ≤ d := (Nat.le_mul_of_pos_left _ (show 0 < ratio K by
    unfold ratio;positivity)).trans lo
  have e := Spacing.alerts_size g cap o mark sub (show r ≤ 2*d by omega)
  calc
    _ ≤ 2*K*(140040*S.card^2*(2*r)*(3*d)) :=
      Nat.mul_le_mul_left _ (e.trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)))
    _ = S.card^2*(ratio K*r*d) := by unfold ratio;ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [sq];exact Nat.mul_le_mul_right _ lo)

theorem blocked_bill (K : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, 0 < N ∧ ∀ {S : Finset ℝ²} {T : Finset Line}
      {d r : ℕ} {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²}
      {P : Finset (ℝ² × ℝ²)}, N ≤ d → N ≤ S.card → 0 < r → ratio K*r ≤ d →
      NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
      Ordered S T h v → Marked S T y → N*P.card ≤ S.card^2 →
      K*(blocked S T h v y d r P).card ≤ S.card^2*d^2 := by
  obtain ⟨J,jp,w⟩ := Flow.few_linked (8*K) (by positivity)
  refine ⟨2*J,by omega,?_⟩
  intro S T d r h v y P dn sn rp lo cap g sub o mark sm
  have one : 2*J*S.card ≤ S.card^2 := by rw [sq];exact Nat.mul_le_mul_right _ sn
  have a : J*Zone.budget (rows S (P ∪ S.diag)) S ≤ S.card^2 := by
    refine (Nat.mul_le_mul_left _ ((Glass.rows_count ..).trans (card_union_le ..))).trans ?_
    rw [diag_card,mul_add]
    rw [mul_assoc 2] at one sm
    omega
  have b := w (by omega : J ≤ S.card) (by omega : J ≤ 2*d) cap g sub o mark
    (fun _ _ => filter_subset ..) a
  have c := blocked_cost kp rp lo cap g o mark sub
  rw [show S.card^2*(2*d)^2 = 4*(S.card^2*d^2) by ring,mul_assoc 8] at b
  rw [mul_assoc 2] at c
  refine (Nat.mul_le_mul_left K (card_union_le ..)).trans ?_
  rw [mul_add]
  unfold rows
  omega

def Opposite (S : Finset ℝ²) (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (r : ℕ) (P : Finset (ℝ² × ℝ²)) (l k : Line) :=
  Distinct S l k ∧ Spread S h v y l k r ∧
    ∀ p ∈ S, p ∈ l → ∀ q ∈ S, q ∈ k → (p,q) ∉ P

lemma clear (g : Good S h) (o : Ordered S T h v) (mark : Marked S T y)
    (sub : ∀ l ∈ T, l ∈ four S) (el : l ∈ T) (ek : k ∈ T)
    (close : dist (code S h v y l) (code S h v y k) ≤ 2*d)
    (ok : (l,k) ∉ blocked S T h v y d r P) : Opposite S h v y r P l k := by
  have u : (l,k) ∈ neighbors S T h v y (2*d) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨el,ek⟩,close⟩
  have x (p) (ep : p ∈ S) (a : p ∈ l) (q) (eq : q ∈ S) (b : q ∈ k) :
      (p,q) ∉ P ∪ S.diag := fun w => ok (mem_union_right _
        (mem_filter.mpr ⟨u,p,ep,a,q,mem_filter.mpr ⟨eq,w⟩,b⟩))
  have n : Distinct S l k := fun p ep i q eq j w =>
    x _ ep i _ eq j (mem_union_right _ (mem_diag.mpr ⟨ep,w⟩))
  exact ⟨n,Spacing.spread g o mark sub u n (fun a => ok (mem_union_left _ a)),
    fun _ i a _ j b w => x _ i a _ j b (mem_union_left _ w)⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.blocked_cost
#print axioms OrchardRoots.Frame.blocked_bill
#print axioms OrchardRoots.Frame.clear

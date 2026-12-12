import ColumnSextic

/-!
# Where the second endpoint has only one direction, a common conic transmits the sextic to the first
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {A : Finset P} {E U : Finset (P × P)} {k n C R H : ℕ}
  {x z a : P} {s : P → P → ℝ} {u v g h : P → P}
variable {G : Curve} {Y : Finset P}

lemma singular_rows (hk : 0 < k) (cap : Capped Y k)
    (d : Chords A E s) (o : Two E s u v g h) (f : Full E u v)
    (gd : G.totalDegree ≤ 6) (many : 2*k+12 < Y.card)
    (ax : a ≠ x) (adj : ∀ z ∈ Y, (a,z) ∈ E ∧ (x,z) ∈ E)
    (zeros : ∀ z ∈ Y, value G z = 0) (sing : ∀ z ∈ Y, wedge (g z) (h z) = 0) :
    value G a = 0 := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Y.card by omega)
  have ne := Q_ne (X := id) (i := a) (j := x) (u := u) (v := v)
    (f _ (adj b hb).1) (f _ (adj b hb).2) ax
  by_contra bad
  refine ne (Local.through_fixed cap hk (quad_degree ..) gd ?_ zeros many
    (quad_zero_left ..) bad)
  intro z hz
  have w := bracket (X := id) (i := a) (j := x) o (adj z hz).1 (adj z hz).2
  rw [sing z hz,zero_mul] at w
  exact (mul_eq_zero.mp w).resolve_left (mul_ne_zero (d.nz _ _) (d.nz _ _))

set_option maxHeartbeats 600000 in
lemma transmit (hk : 0 < k) (an : A.card ≤ n) (cap : Capped A k)
    (d : Chords A E s) (o : Two E s u v g h) (f : Full E u v)
    (gd : G.totalDegree ≤ 6)
    (off : ∀ e ∈ E, value G e.1 ≠ 0) (onG : ∀ e ∈ E, value G e.2 = 0)
    (sing : ∀ e ∈ E, wedge (g e.2) (h e.2) = 0)
    {K : ℕ} (big : K*(2*k+12) < n) (us : U ⊆ E) (mass : n^2 ≤ K*U.card)
    {B : Finset P} (bm : B.card = 2) (adj : ∀ x ∈ B, ∀ e ∈ U, (x,e.2) ∈ E) :
    False := by
  let Y := U.image Prod.snd
  have ys : Y ⊆ A := image_subset_iff.mpr (fun e h => d.right _ (us h))
  have prod : U ⊆ A ×ˢ Y := fun e h => mem_product.mpr ⟨d.left _ (us h),mem_image_of_mem _ h⟩
  have few := card_le_card prod
  rw [card_product] at few
  have many : 2*k+12 < Y.card := by
    by_contra! q
    have w := (mass.trans (Nat.mul_le_mul_left K (few.trans (Nat.mul_le_mul an q))))
    rw [sq,mul_left_comm K n] at w
    exact big.not_ge (Nat.le_of_mul_le_mul_left w (by omega))
  obtain ⟨a,ha,x,hx,ax⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have p (z) (hz : z ∈ Y) : (a,z) ∈ E ∧ (x,z) ∈ E := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact ⟨adj _ ha _ he,adj _ hx _ he⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Y.card by omega)
  have az : value G a = 0 := singular_rows hk (Local.cap_subset cap ys) d o f gd many ax p
    (fun z h => onG (a,z) (p z h).1) (fun z h => sing (a,z) (p z h).1)
  exact off (a,b) (p b hb).1 az

theorem singular_sparse (k C : ℕ) (hk : 0 < k) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {A : Finset P} {E : Finset (P × P)} {s : P → P → ℝ} {n : ℕ}
        {u v g h : P → P} {G : Curve}, N ≤ n → A.card ≤ n → Capped A k → Chords A E s →
        Two E s u v g h → Full E u v → G.totalDegree ≤ 6 →
        (∀ e ∈ E, value G e.1 ≠ 0) → (∀ e ∈ E, value G e.2 = 0) →
        (∀ e ∈ E, wedge (g e.2) (h e.2) = 0) → C*E.card < n^2 := by
  obtain ⟨K,H,_,hp,sel⟩ := choose_frame 2 C cp
  obtain ⟨N,few⟩ := uncrowded k 1 H hk one_pos hp
  refine ⟨max (max N H) (K*(2*k+12)+1),?_⟩
  intro A E s n u v g h G big an cap d o f gd off onG sing
  obtain ⟨sn,size⟩ := max_le_iff.mp big
  obtain ⟨nn,hn⟩ := max_le_iff.mp sn
  by_contra! mass
  obtain ⟨B,_,bm,_,U,us,q,c⟩ := sel hn an d mass (few nn an cap d)
  exact transmit hk an cap d o f gd off onG sing size us q bm c

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.singular_sparse

import Mathlib

namespace CarrierOrders

abbrev Point := ℝ × ℝ

def orient (a b q : Point) : ℝ :=
  (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1)

noncomputable def sight (q a : Point) : ℝ := (a.2 - q.2) / (a.1 - q.1)

def height (p : Point) (s x : ℝ) : ℝ := p.2 + s * (x - p.1)

theorem height_change (a b : Point) (s t x : ℝ)
    (h : b.2 - a.2 = s * (b.1 - a.1)) :
    height b t x - height a s x = (t - s) * (x - b.1) := by
  unfold height
  linear_combination h

theorem height_increases (a b : Point) (s t x : ℝ)
    (h : b.2 - a.2 = s * (b.1 - a.1)) (hs : s ≤ t) (hx : b.1 ≤ x) :
    height a s x ≤ height b t x := by
  apply sub_nonneg.mp
  rw [height_change a b s t x h]
  exact mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hx)

theorem height_decreases (a b : Point) (s t x : ℝ)
    (h : b.2 - a.2 = s * (b.1 - a.1)) (hs : s ≤ t) (hx : x ≤ b.1) :
    height b t x ≤ height a s x := by
  apply sub_nonpos.mp
  rw [height_change a b s t x h]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) (sub_nonpos.mpr hx)

theorem height_orient (a b q : Point) (s : ℝ)
    (h : b.2 - a.2 = s * (b.1 - a.1)) :
    orient a b q = (b.1 - a.1) * (q.2 - height a s q.1) := by
  unfold orient height
  rw [h]
  ring

theorem sight_diff (a b q : Point) (ha : a.1 ≠ q.1) (hb : b.1 ≠ q.1) :
    sight q b - sight q a = orient a b q / ((a.1 - q.1) * (b.1 - q.1)) := by
  unfold sight orient
  field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr hb]
  ring

/-- A sign ±1 can be used for either angular orientation. -/
theorem oriented_sight_iff (a b q : Point) (σ : ℝ)
    (hab : 0 < (a.1 - q.1) * (b.1 - q.1)) :
    0 < σ * orient a b q ↔ σ * sight q a < σ * sight q b := by
  have ha : a.1 ≠ q.1 := fun h => by simp [h] at hab
  have hb : b.1 ≠ q.1 := fun h => by simp [h] at hab
  rw [← sub_pos (a := σ * sight q b) (b := σ * sight q a), ← mul_sub, sight_diff a b q ha hb, ← mul_div_assoc,
    div_pos_iff_of_pos_right hab]

/-- Certify all the secants of a finite block from its consecutive secants. -/
theorem all_secants {n : ℕ} (p : Fin (n + 1) → Point) (q : Point) (σ : ℝ)
    (hside : ∀ i j, 0 < ((p i).1 - q.1) * ((p j).1 - q.1))
    (hadj : ∀ i : Fin n, 0 < σ * orient (p i.castSucc) (p i.succ) q) :
    ∀ i j, i < j → 0 < σ * orient (p i) (p j) q := by
  have hs : StrictMono (fun i => σ * sight q (p i)) :=
    Fin.strictMono_iff_lt_succ.mpr fun i =>
      (oriented_sight_iff _ _ _ _ (hside _ _)).mp (hadj i)
  exact fun i j hij => (oriented_sight_iff _ _ _ _ (hside _ _)).mpr (hs hij)

theorem strict_halfplane_convex (a b : Point) (σ : ℝ) :
    Convex ℝ {q : Point | 0 < σ * orient a b q} := by
  intro x hx y hy u v hu hv huv
  change 0 < σ * orient a b x at hx
  change 0 < σ * orient a b y at hy
  change 0 < σ * ((b.1 - a.1) * (u * x.2 + v * y.2 - a.2) -
    (b.2 - a.2) * (u * x.1 + v * y.1 - a.1))
  have hpos : 0 < u * (σ * orient a b x) + v * (σ * orient a b y) := by
    rcases eq_or_lt_of_le hu with h | h
    · have h' : v = 1 := by linarith
      simpa [← h, h'] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hv hy.le)
  convert hpos using 1
  unfold orient
  linear_combination (σ * ((b.1 - a.1) * a.2 - (b.2 - a.2) * a.1)) * huv

theorem hull_avoids_secant (a b : Point) (σ : ℝ) (S : Set Point)
    (h : ∀ q ∈ S, 0 < σ * orient a b q) :
    ∀ q ∈ convexHull ℝ S, orient a b q ≠ 0 := by
  have hsub := convexHull_min (t := {q : Point | 0 < σ * orient a b q}) h
    (strict_halfplane_convex a b σ)
  intro q hq he
  have hp : 0 < σ * orient a b q := hsub hq
  simp [he] at hp

#print axioms all_secants
#print axioms hull_avoids_secant
end CarrierOrders

import CubicExchange

namespace CubicGridColumns

open CubicExchange Matrix
open scoped Matrix

abbrev V := Fin 3 → ℝ

/-- Coordinates whose first two entries are the chosen row equations. -/
theorem row_chart (l m : V) (hd : LinearIndependent ℝ ![l,m]) :
    ∃ T : V ≃ₗ[ℝ] V, ∀ p, T p 0 = l ⬝ᵥ p ∧ T p 1 = m ⬝ᵥ p := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![l,m,l ⨯₃ m]
  have hn : l ⨯₃ m ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hd
  have hM : M.det ≠ 0 := by
    change Matrix.det ![l,m,l ⨯₃ m] ≠ 0
    rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation m]
    exact fun h => hn (dotProduct_self_eq_zero.mp h)
  let ins : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hM)
  exact ⟨M.toLinearEquiv' ins, fun _ => ⟨rfl,rfl⟩⟩

variable {K : Type*} [Field K]

/-- Coefficients of the restriction of three column forms to one axis row. -/
def rowCoeffs (u v : Triple K) : Triple K :=
  ⟨u.x*v.y*v.z + v.x*u.y*v.z + v.x*v.y*u.z,
   v.x*u.y*u.z + u.x*v.y*u.z + u.x*u.y*v.z, u.x*u.y*u.z⟩

/-- All coefficients of the product of three arbitrary homogeneous linear forms. -/
def productCubic (a b c : Triple K) : CubicExchange.Cubic K :=
  let zs : Triple K := ⟨a.z,b.z,c.z⟩
  { lead := a.z*b.z*c.z
    xRow := rowCoeffs ⟨a.x,b.x,c.x⟩ zs
    yRow := rowCoeffs ⟨a.y,b.y,c.y⟩ zs
    mixed := ⟨a.y*b.x*c.x + a.x*b.y*c.x + a.x*b.x*c.y,
              a.x*b.y*c.y + a.y*b.x*c.y + a.y*b.y*c.x,
              a.x*b.y*c.z + a.x*b.z*c.y + a.y*b.x*c.z +
              a.y*b.z*c.x + a.z*b.x*c.y + a.z*b.y*c.x⟩ }

theorem eval_product (a b c p : Triple K) :
    eval (productCubic a b c) p = linear a p * linear b p * linear c p := by
  unfold eval binary productCubic rowCoeffs linear
  dsimp
  ring

/-- Projective inequality on homogeneous representatives, including a guard
against the zero vector: at least one of the three minors is nonzero. -/
def apart (p q : Triple K) : Prop :=
  p.x*q.y ≠ p.y*q.x ∨ p.x*q.z ≠ p.z*q.x ∨ p.y*q.z ≠ p.z*q.y

def onX (a : Triple K) : Triple K := ⟨a.z,0,-a.x⟩
def onY (a : Triple K) : Triple K := ⟨0,a.z,-a.y⟩

/-- Distinct intersections of this column with the two rows imply that its
equation does not vanish at their common point [0:0:1]. -/
theorem column_chart (a : Triple K) (h : apart (onX a) (onY a)) : a.z ≠ 0 := by
  intro hz
  simpa [apart,onX,onY,hz] using h

def xRoot (a : Triple K) := -a.x / a.z
def yRoot (a : Triple K) := -a.y / a.z

theorem x_roots_distinct (a b : Triple K) (ha : a.z ≠ 0) (hb : b.z ≠ 0)
    (h : apart (onX a) (onX b)) : xRoot a ≠ xRoot b := by
  simp [apart,onX] at h
  intro he
  have eq := (div_eq_div_iff ha hb).mp he
  apply h
  linear_combination eq

theorem y_roots_distinct (a b : Triple K) (ha : a.z ≠ 0) (hb : b.z ≠ 0)
    (h : apart (onY a) (onY b)) : yRoot a ≠ yRoot b := by
  simp [apart,onY] at h
  intro he
  have eq := (div_eq_div_iff ha hb).mp he
  apply h
  linear_combination eq

/-- Incidence on the normalized first six intersections, with no assumption
about comparison-cubic restrictions or their scalar factors. -/
def fullRows (f : CubicExchange.Cubic K) (a b c : Triple K) : Prop :=
  ∀ l ∈ [a,b,c], eval f (onX l) = 0 ∧ eval f (onY l) = 0

private theorem scale_root (m : K) (t : Triple K) (u z : K) (hu : u ≠ 0)
    (h : binary m t u z = 0) : binary m t 1 (z/u) = 0 := by
  unfold binary at *
  field_simp [hu]
  linear_combination h

private theorem rows_to_roots (f : CubicExchange.Cubic K) (a b c : Triple K)
    (ha : a.z ≠ 0) (hb : b.z ≠ 0) (hc : c.z ≠ 0)
    (r s : Roots K) (hr : r.toTriple = ⟨xRoot a,xRoot b,xRoot c⟩)
    (hs : s.toTriple = ⟨yRoot a,yRoot b,yRoot c⟩) (h : fullRows f a b c) :
    twoRows f r s := by
  have one (l : Triple K) (hl : l ∈ [a,b,c]) (hz : l.z ≠ 0) :
      binary f.lead f.xRow 1 (xRoot l) = 0 ∧ binary f.lead f.yRow 1 (yRoot l) = 0 := by
    obtain ⟨hx,hy⟩ := h l hl
    constructor
    · apply scale_root _ _ _ _ hz
      simpa [eval,onX,binary] using hx
    · apply scale_root _ _ _ _ hz
      simpa [eval,onY,binary,add_comm,add_sub_cancel_left] using hy
  have h1 := one a (by simp) ha
  have h2 := one b (by simp) hb
  have h3 := one c (by simp) hc
  change (binary _ _ 1 r.toTriple.x = 0 ∧ binary _ _ 1 r.toTriple.y = 0 ∧
      binary _ _ 1 r.toTriple.z = 0) ∧
    (binary _ _ 1 s.toTriple.x = 0 ∧ binary _ _ 1 s.toTriple.y = 0 ∧
      binary _ _ 1 s.toTriple.z = 0)
  rw [hr,hs]
  exact ⟨⟨h1.1,h2.1,h3.1⟩,⟨h1.2,h2.2,h3.2⟩⟩

private theorem off_axes (l p : Triple K) (h : linear l p = 0)
    (hx : apart p (onX l)) (hy : apart p (onY l)) : p.x*p.y ≠ 0 := by
  apply mul_ne_zero
  · intro hz
    simp [apart,onY,hz] at hy
    unfold linear at h
    rw [hz] at h
    apply hy
    linear_combination -h
  · intro hz
    simp [apart,onX,hz] at hx
    unfold linear at h
    rw [hz] at h
    apply hx
    linear_combination -h

/-- Nine-point exchange with three actual column equations. The first two
rows are the axes, the third is parametrized by p and q. All nonzero chart
denominators and the nonvanishing of the column product at the row crossing
are deduced from projective distinctness. -/
theorem columns_ninth (h : CubicExchange.Cubic K) (a b c p q : Triple K) (i j : K)
    (hcross : ∀ l ∈ [a,b,c], apart (onX l) (onY l))
    (hx : [onX a,onX b,onX c].Pairwise apart)
    (hy : [onY a,onY b,onY c].Pairwise apart)
    (hh : fullRows h a b c)
    (ha : linear a p = 0) (hb : linear b q = 0)
    (hc : linear c (combination i j p q) = 0)
    (hp : apart p (onX a) ∧ apart p (onY a))
    (hq : apart q (onX b) ∧ apart q (onY b))
    (hp₀ : eval h p = 0) (hq₀ : eval h q = 0) :
    eval h (combination i j p q) = 0 := by
  have az := column_chart a (hcross a (by simp))
  have bz := column_chart b (hcross b (by simp))
  have cz := column_chart c (hcross c (by simp))
  simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton,
    forall_eq_or_imp, forall_eq, List.not_mem_nil, false_implies, implies_true,
    List.Pairwise.nil, and_true] at hx hy
  let r : Roots K := ⟨⟨xRoot a,xRoot b,xRoot c⟩,
    x_roots_distinct a b az bz hx.1.1, x_roots_distinct a c az cz hx.1.2,
    x_roots_distinct b c bz cz hx.2⟩
  let s : Roots K := ⟨⟨yRoot a,yRoot b,yRoot c⟩,
    y_roots_distinct a b az bz hy.1.1, y_roots_distinct a c az cz hy.1.2,
    y_roots_distinct b c bz cz hy.2⟩
  have gRows : fullRows (productCubic a b c) a b c := by
    intro l hl
    have hx₀ : linear l (onX l) = 0 := by simp [linear,onX,mul_comm]
    have hy₀ : linear l (onY l) = 0 := by simp [linear,onY,mul_comm]
    simp at hl
    rcases hl with rfl | rfl | rfl <;> simp [eval_product,hx₀,hy₀]
  apply ninth_point h (productCubic a b c) r s
    (rows_to_roots _ a b c az bz cz r s rfl rfl hh)
    (rows_to_roots _ a b c az bz cz r s rfl rfl gRows)
    (mul_ne_zero (mul_ne_zero az bz) cz) p q i j
    (off_axes a p ha hp.1 hp.2) (off_axes b q hb hq.1 hq.2) hp₀ hq₀
  · simp [eval_product,ha]
  · simp [eval_product,hb]
  · simp [eval_product,hc]

end CubicGridColumns

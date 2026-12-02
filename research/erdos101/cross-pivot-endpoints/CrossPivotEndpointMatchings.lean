import Mathlib

/-! Endpoint matchings for two genuine row transitions. A table is obtained by
retaining one marked role on each selected physical four-point carrier. -/
namespace CrossPivotEndpointMatchings

structure MarkedTable (A U X : Type*) where
  cell : A → U → X → Prop
  outUnique : ∀ {a u x y}, cell a u x → cell a u y → x = y
  colUnique : ∀ {a u v x}, cell a u x → cell a v x → u = v
  rowUnique : ∀ {a b u x}, cell a u x → cell b u x → a = b

variable {A U X : Type*} (T : MarkedTable A U X)

/-- A start in root row a uses pivot b, returns to that row at a physical
marked output, then uses pivot c. The terminal mark d need not be on a root carrier. -/
def Route (a : A) (u : U) (d : X) (b c : A) : Prop :=
  ∃ x v, T.cell b u x ∧ T.cell a v x ∧ T.cell c v d

theorem route_right_unique {a b c e : A} {u : U} {d : X}
    (p : Route T a u d b c) (q : Route T a u d b e) : c = e := by
  obtain ⟨x,v,hb,ha,hc⟩ := p
  obtain ⟨y,w,hb',ha',he⟩ := q
  have hxy := T.outUnique hb hb'
  subst y
  have hvw := T.colUnique ha ha'
  subst w
  exact T.rowUnique hc he

theorem route_left_unique {a b c e : A} {u : U} {d : X}
    (p : Route T a u d b c) (q : Route T a u d e c) : b = e := by
  obtain ⟨x,v,hb,ha,hc⟩ := p
  obtain ⟨y,w,he,ha',hc'⟩ := q
  have hvw := T.colUnique hc hc'
  subst w
  have hxy := T.outUnique ha ha'
  subst y
  exact T.rowUnique hb he

theorem route_end_unique {a b c : A} {u : U} {d e : X}
    (p : Route T a u d b c) (q : Route T a u e b c) : d = e := by
  obtain ⟨x,v,hb,ha,hc⟩ := p
  obtain ⟨y,w,hb',ha',hc'⟩ := q
  have hxy := T.outUnique hb hb'
  subst y
  have hvw := T.colUnique ha ha'
  subst w
  exact T.outUnique hc hc'

/-- At a fixed marked start and end the ordered pivot pairs are a matching. -/
theorem endpoint_card_le (rows : Finset A) (pairs : Finset (A × A)) {a : A} {u : U} {d : X}
    (valid : ∀ e ∈ pairs, Route T a u d e.1 e.2) (inside : ∀ e ∈ pairs, e.1 ∈ rows) :
    pairs.card ≤ rows.card := by
  apply Finset.card_le_card_of_injOn Prod.fst inside
  intro x hx y hy eq
  apply Prod.ext eq
  have p := valid x hx
  have q := valid y hy
  change x.1 = y.1 at eq
  rw [eq] at p
  exact route_right_unique T p q

/-- Keep both actual terminal marks. Two such marks identify their original
line. At a fixed start and frozen first role they identify the entire route. -/
theorem paired_endpoint_unique {Y : Type*} (fourth : A → U → Y)
    (carrier : ∀ {c e v w d}, T.cell c v d → T.cell e w d →
      fourth c v = fourth e w → c = e ∧ v = w)
    {a b c e f : A} {u v w : U} {p q d : X}
    (bu : T.cell b u p) (av : T.cell a v p) (cv : T.cell c v d)
    (eu : T.cell e u q) (aw : T.cell a w q) (fw : T.cell f w d)
    (sharedFourth : fourth c v = fourth f w) : b = e ∧ c = f := by
  obtain ⟨cf, vw⟩ := carrier cv fw sharedFourth
  subst w
  have pq := T.outUnique av aw
  subst q
  exact ⟨T.rowUnique bu eu, cf⟩

/-- Two applications of Cauchy–Schwarz to terminal degrees and codegrees.
The equality counts the ordered pairs of neighbors at each fourth mark. -/
theorem terminal_rectangle_moment {Y P : Type*} (right : Finset Y) (pairs : Finset P)
    (degree : Y → ℕ) (codegree : P → ℕ)
    (wedge : ∑ p ∈ pairs, codegree p = ∑ y ∈ right, degree y ^ 2) :
    (∑ y ∈ right, degree y)^4 ≤
      right.card^2 * pairs.card * ∑ p ∈ pairs, codegree p ^ 2 := by
  have first := right.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℕ)) degree
  have second := pairs.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℕ)) codegree
  simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one] at first second
  calc
    _ = ((∑ y ∈ right, degree y)^2)^2 := by ring
    _ ≤ (right.card * ∑ y ∈ right, degree y ^ 2)^2 := Nat.pow_le_pow_left first 2
    _ = right.card^2 * (∑ p ∈ pairs, codegree p)^2 := by rw [wedge]; ring
    _ ≤ right.card^2 * (pairs.card * ∑ p ∈ pairs, codegree p^2) :=
      Nat.mul_le_mul_left _ second
    _ = _ := by ring

/-- Removing every route landing in a fiber with fewer than k witnesses
costs at most k times the number of possible terminal marks. -/
theorem heavy_endpoint_budget {K D : Type*} [DecidableEq D] (routes : Finset K)
    (ends : Finset D) (dest : K → D) (covered : ∀ r ∈ routes, dest r ∈ ends) (k : ℕ) :
    routes.card ≤ ends.card*k +
      (routes.filter fun r => k ≤ (routes.filter fun q => dest q = dest r).card).card := by
  classical
  let keep := routes.filter fun r => k ≤ (routes.filter fun q => dest q = dest r).card
  have mass (all : Finset K) (h : ∀ r ∈ all, dest r ∈ ends) :
      ∑ d ∈ ends, (all.filter fun r => dest r = d).card = all.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    rw [Finset.filter_eq_self.mpr h]
  have each (d : D) : (routes.filter fun r => dest r = d).card ≤
      k + (keep.filter fun r => dest r = d).card := by
    by_cases high : k ≤ (routes.filter fun r => dest r = d).card
    · have eq : (routes.filter fun r => dest r = d) = keep.filter fun r => dest r = d := by
        ext r
        constructor
        · intro hr
          obtain ⟨mem, hd⟩ := Finset.mem_filter.mp hr
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_filter.mpr ⟨mem, ?_⟩, hd⟩
          simpa only [hd] using high
        · intro hr
          obtain ⟨retained, hd⟩ := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp retained).1, hd⟩
      rw [eq]
      omega
    · omega
  have hkeep : ∀ r ∈ keep, dest r ∈ ends := fun r hr => covered r (Finset.mem_filter.mp hr).1
  calc
    _ = ∑ d ∈ ends, (routes.filter fun r => dest r = d).card := (mass routes covered).symm
    _ ≤ ∑ d ∈ ends, (k + (keep.filter fun r => dest r = d).card) :=
      Finset.sum_le_sum fun d _ => each d
    _ = _ := by rw [Finset.sum_add_distrib, mass keep hkeep]; simp [keep]

/-- Two input-column witnesses with a common physical mark constitute the
actual rooted shift equation. The additive group can be modular. -/
def RootRule {G : Type*} [AddCommGroup G] (a : A) (value : X → G) (shift : A → G) : Prop :=
  ∀ {b u z x}, T.cell a u z → T.cell b u x → value x = value z + shift b

theorem route_value {G : Type*} [AddCommGroup G] {a b c : A} {u : U} {z d : X}
    {value : X → G} {shift : A → G} (rule : RootRule T a value shift)
    (base : T.cell a u z) (p : Route T a u d b c) :
    value d = value z + (shift b + shift c) := by
  obtain ⟨x,v,hb,ha,hc⟩ := p
  rw [rule ha hc, rule base hb, add_assoc]

theorem same_endpoint_sum {G : Type*} [AddCommGroup G] {a b c e f : A}
    {u : U} {z d : X} {value : X → G} {shift : A → G}
    (rule : RootRule T a value shift) (base : T.cell a u z)
    (p : Route T a u d b c) (q : Route T a u d e f) :
    shift b + shift c = shift e + shift f :=
  add_left_cancel ((route_value T rule base p).symm.trans (route_value T rule base q))

theorem chain_forces_tie {G : Type*} [AddCommGroup G] {a b c e : A}
    {u : U} {z d : X} {value : X → G} {shift : A → G}
    (rule : RootRule T a value shift) (base : T.cell a u z)
    (p : Route T a u d b c) (q : Route T a u d c e) : shift b = shift e := by
  apply add_right_cancel (b := shift c)
  simpa only [add_comm (shift c) (shift e)] using same_endpoint_sum T rule base p q

theorem chain_reverses_of_injective {G : Type*} [AddCommGroup G] {a b c e : A}
    {u : U} {z d : X} {value : X → G} {shift : A → G}
    (rule : RootRule T a value shift) (base : T.cell a u z)
    (inj : Function.Injective shift) (p : Route T a u d b c) (q : Route T a u d c e) :
    Route T a u d c b := by
  have eq := inj (chain_forces_tie T rule base p q)
  simpa only [eq] using q

variable {F : Type*} [CommRing F]

/-- Slope of the map between the parallel lines in the geometric control. -/
def slope (k s : F) := 1-k+k*s
def offset (k s : F) := -k*s^2
def output (k s u : F) := slope k s*u + offset k s

theorem pivot_on_carrier (s u : F) :
    (1-s)*u + ((s-1)*u-s^2) = -s^2 := by ring

theorem row_collision (s t u : F) :
    output 1 s u-output 1 t u=(s-t)*(u-s-t) := by unfold output slope offset; ring

def numerator (k r a b c u : F) :=
  slope r c*(output k b u-offset k a)+offset r c*slope k a

def test (k l r a b c u : F) :=
  numerator k r a b c u*slope l a-numerator l r a c b u*slope k a

def coeff (k l r a b c : F) :=
  slope r c*slope k b*slope l a-slope r b*slope l c*slope k a

theorem path_numerator {k r a b c u v : F} (first : output k a v=output k b u) :
    numerator k r a b c u=slope k a*output r c v := by
  unfold numerator
  rw [← first]
  unfold output
  ring

theorem equality_hits_test {k l r a b c u v w : F}
    (first : output k a v=output k b u) (second : output l a w=output l c u)
    (last : output r c v=output r b w) : test k l r a b c u=0 := by
  unfold test
  rw [path_numerator first, path_numerator second, last]
  ring

theorem test_difference (k l r a b c u v : F) :
    test k l r a b c u-test k l r a b c v=coeff k l r a b c*(u-v) := by
  unfold test numerator output coeff
  ring

theorem same_station (k a b c u : F) :
    test k k k a b c u = slope k a*k^2*(b-a)*(c-a)*(c-b) := by
  unfold test numerator output slope offset
  ring

theorem different_last (k r a b c : F) :
    coeff k k r a b c=slope k a*(r-k)*(c-b) := by unfold coeff slope; ring

theorem different_first (k r a b c : F) :
    coeff k r r a b c=slope r c*(k-r)*(b-a) := by unfold coeff slope; ring

theorem different_second (k r a b c : F) :
    coeff r k r a b c=slope r b*(r-k)*(c-a) := by unfold coeff slope; ring

theorem at_most_one_start [IsDomain F] {k l r a b c u v : F}
    (linear : coeff k l r a b c≠0) (atU : test k l r a b c u=0)
    (atV : test k l r a b c v=0) : u=v := by
  have product := (test_difference k l r a b c u v).symm
  rw [atU, atV, sub_self] at product
  exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left linear)

end CrossPivotEndpointMatchings

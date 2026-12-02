import Mathlib

/-! Fourth intersections on a quartic graph, and common endpoints of actual
three-anchor paths. The coefficient formulas eliminate only marked abscissas. -/

namespace QuarticFourthMarks

open Polynomial Finset
open scoped BigOperators Classical

variable {R : Type*} [CommRing R]

def height (L x : R) : R := x^4 - L*x^2

def chord (L s x y : R) : R :=
  x^2 + x*y + y^2 + s*(x+y) + s^2 - L

/-- The affine collinearity determinant of the three curve points. -/
theorem area_factor (L s x y : R) :
    (x-s)*(height L y-height L s) - (y-s)*(height L x-height L s) =
      (x-s)*(y-s)*(y-x)*chord L s x y := by
  unfold height chord
  ring

theorem chord_of_marks {L s x y : ℝ} (hs : x ≠ s) (hy : y ≠ s) (hx : y ≠ x)
    (collinear : (x-s)*(height L y-height L s) - (y-s)*(height L x-height L s) = 0) :
    chord L s x y = 0 := by
  rw [area_factor] at collinear
  exact (mul_eq_zero.mp collinear).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs) (sub_ne_zero.mpr hy)) (sub_ne_zero.mpr hx))

def other (s x y : R) : R := -s-x-y

theorem fourth_on_chord (L s x y : R) :
    chord L s x (other s x y) = chord L s x y := by unfold chord other; ring

/-- After the first two abscissas are specified, the two possible remaining
intersections form the roots of this quadratic, including multiplicity. -/
theorem actual_fourth {L s x y z : ℝ} (h : chord L s x y = 0) (h' : chord L s x z = 0)
    (hne : z ≠ y) : z = other s x y := by
  have eq : (z-y)*(z+s+x+y)=0 := by unfold chord at h h'; linear_combination h'-h
  have := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hne)
  unfold other
  linarith

theorem fourth_moments {L s x y : R} (h : chord L s x y = 0) :
    s+x+y+other s x y = 0 ∧ s^2+x^2+y^2+(other s x y)^2=2*L := by
  unfold other
  constructor
  · ring
  · unfold chord at h
    linear_combination 2*h

/-- On the quartic graph the two residual lines of a commuting grid have
the same fourth parameter, the sum of the original nine parameters. -/
theorem grid_completion_parameter (a b c u v w p q d : R) :
    other (other b u p) (other a q w) (other c v d) = a+b+c+u+v+w+p+q+d ∧
    other (other a p v) (other c u q) (other b w d) = a+b+c+u+v+w+p+q+d := by
  unfold other
  constructor <;> ring

theorem grid_completion_hits_both {L a b c u v w p q d : R}
    (rows : chord L (other b u p) (other a q w) (other c v d) = 0)
    (cols : chord L (other a p v) (other c u q) (other b w d) = 0) :
    chord L (other b u p) (other a q w) (a+b+c+u+v+w+p+q+d) = 0 ∧
    chord L (other a p v) (other c u q) (a+b+c+u+v+w+p+q+d) = 0 := by
  obtain ⟨r, s⟩ := grid_completion_parameter a b c u v w p q d
  constructor
  · simpa only [r] using (fourth_on_chord L _ _ _).trans rows
  · simpa only [s] using (fourth_on_chord L _ _ _).trans cols

theorem chord_quadratic (L s t x : R) :
    chord L s t x = x^2+(s+t)*x+(s^2+s*t+t^2-L) := by unfold chord; ring

/-- The two residual roots of a smooth quartic chord are recovered from the
leading three coefficients after specifying its anchor and column roots. -/
theorem residual_chord_coefficients {A B C s t u v : ℝ} (ha : A ≠ 0)
    (hc : B = -A*(s+t+u+v)) (hq : C = A*(s*t+(s+t)*(u+v)+u*v)) :
    u+v = -B/A-s-t ∧ u*v = C/A-s*t-(s+t)*(u+v) := by
  rw [hc, hq]
  constructor <;> field_simp [ha] <;> ring

def normPair (s p h k : R) : R := k^2 - s*h*k + p*h^2

theorem norm_factor {s p x : R} (hx : x^2+s*x+p=0) (h k : R) :
    normPair s p h k = (h*x+k)*(h*(-s-x)+k) := by
  unfold normPair
  linear_combination h^2*hx

theorem norm_hit {s p x h k : R} (hx : x^2+s*x+p=0) (lin : h*x+k=0) :
    normPair s p h k=0 := by rw [norm_factor hx, lin, zero_mul]

structure MonicFour (R : Type*) where
  cube : R
  square : R
  linear : R
  constant : R

def value (q : MonicFour R) (v : R) : R :=
  v^4+q.cube*v^3+q.square*v^2+q.linear*v+q.constant

/-- Eliminate the first intermediate mark in the path i, j. -/
def twoStep (L i j t : R) : MonicFour R :=
  let s := i+t
  let p := i^2+i*t+t^2-L
  let h := j-s
  let k := j^2-L-p
  ⟨2*j-s, j^2+2*k-s*(j+h)+p, 2*j*k-s*(k+j*h)+2*p*h,
    k^2-s*h*k+p*h^2⟩

theorem two_step_hit {L i j t x v : R} (first : chord L i t x=0)
    (second : chord L j x v=0) : value (twoStep L i j t) v=0 := by
  let s := i+t
  let p := i^2+i*t+t^2-L
  let h := v+j-s
  let k := v^2+j*v+j^2-L-p
  have hx : x^2+s*x+p=0 := (chord_quadratic L i t x).symm.trans first
  have lin : h*x+k=0 := by
    dsimp [h,k,s,p]
    unfold chord at first second
    linear_combination second-first
  have eq : value (twoStep L i j t) v = normPair s p h k := by
    unfold value twoStep normPair
    dsimp [s,p,h,k]
    ring
  exact eq.trans (norm_hit hx lin)

def reduceLinear (q : MonicFour R) (s p : R) : R :=
  -s^3+2*s*p + q.cube*(s^2-p) - q.square*s + q.linear

def reduceConstant (q : MonicFour R) (s p : R) : R :=
  p^2-s^2*p + q.cube*s*p - q.square*p + q.constant

theorem reduce_four (q : MonicFour R) {s p v : R} (hv : v^2+s*v+p=0) :
    value q v = reduceLinear q s p*v+reduceConstant q s p := by
  unfold value reduceLinear reduceConstant
  linear_combination (v^2-s*v+s^2-p+q.cube*(v-s)+q.square)*hv

/-- Necessary endpoint equation for any choices of authentic companions. -/
def endpoint (L i j k t d : R) : R :=
  let q := twoStep L i j t
  let s := k+d
  let p := k^2+k*d+d^2-L
  normPair s p (reduceLinear q s p) (reduceConstant q s p)

theorem endpoint_hit {L i j k t x v d : R} (first : chord L i t x=0)
    (second : chord L j x v=0) (third : chord L k v d=0) : endpoint L i j k t d=0 := by
  let s := k+d
  let p := k^2+k*d+d^2-L
  have hv : v^2+s*v+p=0 := by
    dsimp [s,p]
    unfold chord at third
    linear_combination third
  exact norm_hit hv ((reduce_four (twoStep L i j t) hv).symm.trans (two_step_hit first second))

def forwardMultiplier (d : R) : R :=
  (((((((-100324405805488159*d-1743201863091863021)*d+12044486051218447028)*d+
      211759545941950719153)*d-1211178220093751297969)*d-6987367570507205015250)*d+
      63171101939679430050930)*d-112355990712521999402652)

def reverseMultiplier (d : R) : R :=
  (((((((100324405805488159*d+2044175080508327498)*d-5610987592277000057)*d-
      223463227535311618420)*d+487361594571218573959)*d+7453189397716362895466)*d-
      37739987129847946779906)*d+44678508947593468699536)

theorem endpoint_certificate (d : R) :
    forwardMultiplier d * endpoint 100 2 1 3 4 d + reverseMultiplier d * endpoint 100 3 1 2 4 d =
    13248648208501213896000 := by
  unfold endpoint twoStep normPair reduceLinear reduceConstant forwardMultiplier reverseMultiplier
  dsimp
  ring

theorem no_shared_endpoint {p v q w d : ℝ}
    (bp : chord 100 2 4 p=0) (av : chord 100 1 p v=0) (cd : chord 100 3 v d=0)
    (cq : chord 100 3 4 q=0) (aw : chord 100 1 q w=0) (bd : chord 100 2 w d=0) : False := by
  have cert := endpoint_certificate d
  rw [endpoint_hit bp av cd, endpoint_hit cq aw bd] at cert
  norm_num at cert

noncomputable def pathPolynomial (L i j k : ℝ) : (ℝ[X])[X] :=
  endpoint (C (C L)) (C (C i)) (C (C j)) (C (C k)) (C X) X

theorem map_endpoint {S : Type*} [CommRing S] (f : R →+* S) (L i j k t d : R) :
    f (endpoint L i j k t d) = endpoint (f L) (f i) (f j) (f k) (f t) (f d) := by
  have two : f 2 = 2 := by simpa only [one_add_one_eq_two, map_one] using f.map_add 1 1
  simp [endpoint,twoStep,normPair,reduceLinear,reduceConstant,two]

theorem endpoint_degree (L i j k : ℝ) : (pathPolynomial L i j k).natDegree ≤ 8 := by
  unfold pathPolynomial endpoint normPair reduceLinear reduceConstant twoStep
  dsimp
  compute_degree!

theorem evaluate_path (L i j k t d : ℝ) :
    (eval₂RingHom (evalRingHom t) d) (pathPolynomial L i j k) = endpoint L i j k t d := by
  rw [pathPolynomial, map_endpoint]
  simp

/-- The elimination polynomial vanishes at every common starting column of
the two orders, for every possible choice of their individual companions. -/
noncomputable def startTest (L a b c : ℝ) : ℝ[X] :=
  (pathPolynomial L b a c).resultant (pathPolynomial L c a b) 8 8

theorem specialize_path (L i j k t : ℝ) :
    (pathPolynomial L i j k).map (evalRingHom t) = endpoint (C L) (C i) (C j) (C k) (C t) X := by
  change mapRingHom (evalRingHom t) _ = _
  rw [pathPolynomial, map_endpoint]
  simp

theorem fixture_test_nonzero : startTest 100 1 2 3 ≠ 0 := by
  let f := endpoint 100 2 1 3 4 (X : ℝ[X])
  let g := endpoint 100 3 1 2 4 (X : ℝ[X])
  have hc : IsCoprime f g := by
    let m : ℝ[X] := C ((13248648208501213896000 : ℝ)⁻¹)
    refine ⟨m*forwardMultiplier X,m*reverseMultiplier X,?_⟩
    calc
      _ = m*(forwardMultiplier X * f + reverseMultiplier X * g) := by ring
      _ = m*13248648208501213896000 := congrArg (m*·) (endpoint_certificate (X : ℝ[X]))
      _ = 1 := by
        change C _ * (13248648208501213896000 : ℝ[X]) = 1
        rw [← C_ofNat, ← map_mul]
        norm_num
  have fe : f = X^8 + (16*X^7 -145*X^6 -1982*X^5 +14591*X^4 +53008*X^3
      -700508*X^2 +2088528*X -1945584) := by
    dsimp [f,endpoint,twoStep,normPair,reduceLinear,reduceConstant]; ring
  have ge : g = X^8 + (13*X^7 -196*X^6 -1585*X^5 +21293*X^4 +16834*X^3
      -933540*X^2 +3870168*X -4892688) := by
    dsimp [g,endpoint,twoStep,normPair,reduceLinear,reduceConstant]; ring
  have fd : f.natDegree=8 := by rw [fe]; compute_degree!
  have gd : g.natDegree=8 := by rw [ge]; compute_degree!
  have nonzero : f.resultant g 8 8 ≠ 0 := by
    have exactDegrees : f.resultant g f.natDegree g.natDegree ≠ 0 :=
      fun h => (resultant_eq_zero_iff.mp h).2 hc
    simpa only [fd, gd] using exactDegrees
  intro h
  apply nonzero
  have mapped := congrArg (evalRingHom (4 : ℝ)) h
  unfold startTest at mapped
  rw [← resultant_map_map, specialize_path, specialize_path] at mapped
  simpa [f,g,C_ofNat,C_1] using mapped

theorem shared_start_root {L a b c t p v q w d : ℝ}
    (bp : chord L b t p=0) (av : chord L a p v=0) (cd : chord L c v d=0)
    (cq : chord L c t q=0) (aw : chord L a q w=0) (bd : chord L b w d=0) :
    (startTest L a b c).eval t=0 := by
  obtain ⟨f,g,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant (pathPolynomial L b a c)
    (pathPolynomial L c a b) (endpoint_degree ..) (endpoint_degree ..) (Or.inl (by decide))
  have eq := congrArg (eval₂RingHom (evalRingHom t) d) h
  rw [map_add, map_mul, map_mul, evaluate_path, evaluate_path, endpoint_hit bp av cd,
    endpoint_hit cq aw bd, zero_mul, zero_mul, zero_add] at eq
  simpa [startTest] using eq.symm

theorem shared_start_budget (starts : Finset ℝ) {L a b c : ℝ} (proper : startTest L a b c ≠ 0)
    (paths : ∀ t ∈ starts, ∃ p v q w d, chord L b t p=0 ∧ chord L a p v=0 ∧
        chord L c v d=0 ∧ chord L c t q=0 ∧ chord L a q w=0 ∧ chord L b w d=0) :
    starts.card ≤ (startTest L a b c).natDegree := by
  apply card_le_degree_of_subset_roots
  intro t ht
  obtain ⟨p,v,q,w,d,hp,hv,hd,hq,hw,he⟩ := paths t ht
  exact (mem_roots proper).mpr (shared_start_root hp hv hd hq hw he)

/-- On an affine edge of a nonconcurrent ruling triangle, a quartic F and a
product M of the three column equations have three common marked zeros.
At the two vertices their ratios determine the residual linear form everywhere. -/
theorem residual_interpolation (f m : ℝ[X]) (meets : Finset ℝ) (three : meets.card=3)
    (hf : f.natDegree ≤ 4) (hm : m.natDegree ≤ 3) (zeroOff : m.eval 0 ≠ 0)
    (oneOff : m.eval 1 ≠ 0) (zeros : ∀ x ∈ meets, f.eval x=0 ∧ m.eval x=0) (r : ℝ) :
    f.eval r = m.eval r * ((1-r)*(f.eval 0/m.eval 0)+r*(f.eval 1/m.eval 1)) := by
  classical
  let u := f.eval 0/m.eval 0
  let v := f.eval 1/m.eval 1
  let l : ℝ[X] := C u + X*C (v-u)
  have edge (x : ℝ) : l.eval x = (1-x)*u+x*v := by simp [l]; ring
  have evaleq : f=m*l := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 0 (insert 1 meets))
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [eval_mul, edge]; simp [u]; field_simp
      rcases mem_insert.mp hx with rfl | hx
      · rw [eval_mul, edge]; simp [v]; field_simp
      obtain ⟨fx,mx⟩ := zeros x hx
      simp [fx,mx]
    · have hzero : (0:ℝ) ∉ meets := fun h => zeroOff (zeros _ h).2
      have hone : (1:ℝ) ∉ meets := fun h => oneOff (zeros _ h).2
      have hl : l.natDegree ≤ 1 := by dsimp [l]; compute_degree!
      have hprod := (natDegree_mul_le (p := m) (q := l)).trans (Nat.add_le_add hm hl)
      have hsize : (insert 0 (insert 1 meets)).card=5 := by simp [hzero,hone,three]
      omega
  calc
    _ = (m*l).eval r := congrArg (eval r) evaleq
    _ = _ := by rw [eval_mul,edge]

/-- A grid quartic expressed by its two triples of lines forces the actual
fourth mark on each clean row onto the same residual line. -/
theorem residual_on_line {f row col a b : R} [IsDomain R]
    (decomposition : f = row*a+col*b) (onCurve : f=0) (onRow : row=0) (offColumns : col≠0) :
    b=0 := by
  rw [onCurve,onRow,zero_mul,zero_add] at decomposition
  exact (mul_eq_zero.mp decomposition.symm).resolve_left offColumns

theorem sixteenth_on_quartic {f row col a b : R}
    (decomposition : f=row*a+col*b) (onFirst : a=0) (onSecond : b=0) : f=0 := by
  simp [decomposition,onFirst,onSecond]

/-- Parameterize a genuine four-point carrier. If three of its marked points
lie on a cubic whose restriction to the carrier is nonzero, the fourth is outside. -/
theorem fourth_off_cubic {f : ℝ[X]} (nonzero : f ≠ 0) (degree : f.natDegree ≤ 3)
    (marks : Finset ℝ) (four : marks.card = 4) (fourth : ℝ) (member : fourth ∈ marks)
    (otherThree : ∀ x ∈ marks.erase fourth, f.eval x = 0) : f.eval fourth ≠ 0 := by
  intro hit
  have allRoots : marks.card ≤ f.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    apply (mem_roots nonzero).mpr
    rw [← insert_erase member] at hx
    rcases mem_insert.mp hx with rfl | rest
    · exact hit
    · exact otherThree x rest
  omega

/-- In the split-nodal parameter, the alternative orders agree exactly on any
surviving complete pair of witnessed paths. -/
theorem split_nodal_paths {a b c u p v q w d e : ℝ}
    (bp : b*u*p=1) (av : a*p*v=1) (cf : c*v*d=1)
    (cq : c*u*q=1) (aw : a*q*w=1) (bf : b*w*e=1) : d=e := by
  have hb : b ≠ 0 := by rintro rfl; norm_num at bp
  have hc : c ≠ 0 := by rintro rfl; norm_num at cq
  have hu : u ≠ 0 := by rintro rfl; norm_num at bp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hb hc) hu)
  linear_combination b*u*(a*p)*cf - b*u*(c*d)*av + a*bp -
    c*u*(a*q)*bf + c*u*(b*e)*aw - a*cq

end QuarticFourthMarks

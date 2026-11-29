import Mathlib

/-! Exact determinant and bracket certificates for the twenty rational projective points. -/
namespace Erdos101RainbowFixture

abbrev Point := ℤ × ℤ × ℤ

def marks : List Point := [
  (5,10,1),(10,-30,1),(10,-5,8),(30,10,27),
  (26,130,1),(26,-39,8),(130,-26,125),(39,26,27),
  (910,-1170,343),(520,-65,512),(1170,910,729),(65,520,1),
  (3250,-3510,1189),(260,-585,86),(2145,1300,1464),(3055,7280,179),
  (1950,-260,1461),(5135,-910,4924),(19630,650,21339),(260,585,142)]

def rows := (List.range 4).flatMap fun i => (List.range 4).map fun j =>
  let c := 8 + (8-i-j)%4
  let d := 12 + 4*(i/2) + (4+j-i%2)%4
  (i,4+j,c,d)

def det (a b c : Point) : ℤ :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) + a.2.1*(b.2.2*c.1-b.1*c.2.2) +
  a.2.2*(b.1*c.2.1-b.2.1*c.1)

def x (p : Point) : ℚ := ((p.1 + 97*p.2.1 : ℤ) : ℚ) / (p.2.2 : ℚ)

def ratio (e : ℕ × ℕ × ℕ × ℕ) : ℚ :=
  let (i,j,k,l) := e
  let a := x marks[i]!
  let b := x marks[j]!
  let c := x marks[k]!
  let d := x marks[l]!
  (d-c)*(b-a)/((d-a)*(b-c))

def orbitMin (r : ℚ) := min r (min (1/r) (min (1-r) (min (1/(1-r)) (min (r/(r-1)) ((r-1)/r)))))

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem affine_distinct :
    (marks.all (fun p => p.2.2 != 0)) = true ∧ (marks.map x).Nodup := by decide +kernel

/-- Every line spanned by two different marks contains at most four. -/
theorem line_cap :
    (marks.all fun p => marks.all fun q =>
      p == q || (marks.filter (fun z => det p q z == 0)).length ≤ 4) = true := by decide +kernel

theorem grid_incidences :
    (rows.all fun (a,b,c,d) =>
      det marks[a]! marks[b]! marks[c]! == 0 &&
      det marks[a]! marks[b]! marks[d]! == 0) = true := by decide +kernel

theorem all_shapes_different :
    (rows.map (fun e => orbitMin (ratio e))).Nodup := by decide +kernel

theorem reuse_counts :
    ((List.range 4).all fun k => (rows.filter (fun e => e.2.2.1 == 8+k)).length == 4) = true ∧
    ((List.range 8).all fun k => (rows.filter (fun e => e.2.2.2 == 12+k)).length == 2) = true := by
  decide +kernel

#print axioms affine_distinct
#print axioms line_cap
#print axioms grid_incidences
#print axioms all_shapes_different
#print axioms reuse_counts
end Erdos101RainbowFixture

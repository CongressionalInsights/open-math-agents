import ThreePositions

/-!
# Concurrence of three joins as a quadratic in the first position
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}

def cross (z v : P) : Curve := aff (-wedge z v) v.2 (-v.1)

lemma cross_value (z v p : P) : value (cross z v) p = wedge (p-z) v := by
  rw [cross,aff_value]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

def constDir (g : Pencil) (w : P) : Curve :=
  aff (wedge g.head w) (-g.scale*w.2) (g.scale*w.1)

lemma dir_value (g : Pencil) (w p : P) :
    value (constDir g w) p = wedge (g.atPt p) w := by
  rw [constDir,aff_value]
  simp only [Pencil.atPt,wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

def probe (b : Axis) (g : Pencil) (t : ℝ) : Curve :=
  let R := cross b.base b.dir
  let S := cross b.base (g.atPt b.base)
  let T := constDir g b.dir
  C (b.time-t)*R*S + C (t*(b.time-1))*T*S + C (b.time*(1-t))*T*R

theorem probe_value (b : Axis) (g : Pencil) (t : ℝ) (p : P) :
    value (probe b g t) p = meet ⟨p,g.atPt p,t⟩ b := by
  have h : wedge (p-b.base) (g.atPt b.base) = wedge (p-b.base) (g.atPt p) := by
    simp only [Pencil.atPt,wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have e (z v : P) : eval (atPt p) (cross z v) = wedge (p-z) v := cross_value ..
  have f : eval (atPt p) (constDir g b.dir) = wedge (g.atPt p) b.dir := dir_value ..
  simp only [probe,value,map_add,map_mul,eval_C,e,f,h,meet]

theorem probe_degree (b : Axis) (g : Pencil) (t : ℝ) : (probe b g t).totalDegree ≤ 2 := by
  have f (a : ℝ) (x y : Curve) (dx : x.totalDegree ≤ 1) (dy : y.totalDegree ≤ 1) :
      (C a*x*y).totalDegree ≤ 2 := by
    exact (totalDegree_mul ..).trans
      (Nat.add_le_add ((totalDegree_mul ..).trans (by simp;exact dx)) dy)
  unfold probe
  exact (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans
    (max_le (f _ _ _ (aff_deg ..) (aff_deg ..)) (f _ _ _ (aff_deg ..) (aff_deg ..))))
    (f _ _ _ (aff_deg ..) (aff_deg ..)))

structure Scan (B : Type) where
  vec : B → Pencil
  rate : B → ℝ
  weight : Fin 2 → B → ℝ

def Scan.fn (d : Scan B) (r : Axis × Fin 2) (b : B) :=
  C (d.weight r.2 b) * probe r.1 (d.vec b) (d.rate b)

def Scan.query (d : Scan B) (p : P) (b : B) : Axis :=
  ⟨p,(d.vec b).atPt p,d.rate b⟩

lemma Scan.degree (d : Scan B) (r : Axis × Fin 2) (b : B) : (d.fn r b).totalDegree ≤ 2 := by
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact probe_degree ..

theorem Scan.read (d : Scan B) (r : Axis × Fin 2) (p : P) (b : B) :
    readFn (d.fn r) p b = d.weight r.2 b * meet (d.query p b) r.1 := by
  change eval _ (C _ * _) = _
  rw [map_mul,eval_C]
  exact congrArg _ (probe_value ..)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.probe_value
#print axioms OrchardRoots.Track.probe_degree
#print axioms OrchardRoots.Track.Scan.read

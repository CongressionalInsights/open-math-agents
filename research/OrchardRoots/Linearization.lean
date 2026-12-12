import MovingJoins

/-!
# Linearizing three concurrent joins at the actual marked pivot
-/
namespace OrchardRoots.Motion
open TrivSqZeroExt
noncomputable section

variable {ι : Type} {R : Type*} [CommRing R]

lemma wedge_swap (a b : Pt R) : wedge a b = - wedge b a := by unfold wedge; ring

lemma self_wedge (a : Pt R) : wedge a a = 0 := by unfold wedge; ring

lemma wedge_smul (v w : Pt R) (t : R) : wedge (t • v) w = t * wedge v w := by
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma wedge_smul' (v w : Pt R) (t : R) : wedge v (t • w) = t * wedge v w := by
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma wedge_line (a b : Pt R) (y : Pt R) :
    wedge a b = wedge (a-y) (b-y) + wedge (a-b) y := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma syzygy (a b c y : Pt R) :
    wedge a y * wedge b c + wedge b y * wedge c a + wedge c y * wedge a b = 0 := by
  unfold wedge
  ring

lemma move_origin (x z : ι → Pt R) (y : Pt R) (i j h : ι) :
    trio x z i j h =
    wedge (x i-y) (z i-y) * wedge (x j-z j) (x h-z h) +
    wedge (x j-y) (z j-y) * wedge (x h-z h) (x i-z i) +
    wedge (x h-y) (z h-y) * wedge (x i-z i) (x j-z j) := by
  unfold trio
  rw [wedge_line (x i) (z i) y, wedge_line (x j) (z j) y, wedge_line (x h) (z h) y]
  linear_combination syzygy (x i-z i) (x j-z j) (x h-z h) y

def AtPivot (x z : ι → P) (y : P) (s : ι → ℝ) : Prop :=
  ∀ i, x i-y = (1-s i) • (x i-z i) ∧ z i-y = (-s i) • (x i-z i)

variable {x z u v : ι → P} {y : P} {s : ι → ℝ}

lemma AtPivot.col (p : AtPivot x z y s) (i : ι) : wedge (x i-y) (z i-y) = 0 := by
  rw [(p i).1,(p i).2,wedge_smul,wedge_smul',self_wedge,mul_zero,mul_zero]

lemma AtPivot.perspective (p : AtPivot x z y s) : perspective x z := by
  intro i j h
  rw [move_origin x z y]
  simp [p.col]

def fixedPt (y : P) : Pt D := ((y.1,0),(y.2,0))

def shift (a : ℝ) : D := (0,a)

lemma at_motion (p : AtPivot x z y s) (u : ι → P) (i : ι) :
    wedge (moving x u i - fixedPt y) (moving z 0 i - fixedPt y) =
      shift (s i * wedge (x i-z i) (u i)) := by
  apply TrivSqZeroExt.ext
  · exact p.col i
  have aux : wedge (u i) (z i-y) = s i * wedge (x i-z i) (u i) := by
    rw [(p i).2,wedge_smul',wedge_swap (u i)]
    ring
  rw [← aux]
  change ((x i).1-y.1)*(0-0) + ((u i).1-0)*((z i).2-y.2) -
    (((x i).2-y.2)*(0-0) + ((u i).2-0)*((z i).1-y.1)) =
    (u i).1*((z i).2-y.2)-(u i).2*((z i).1-y.1)
  ring

lemma infinitesimal (a : ℝ) (b : D) : (shift a * b).snd = a*b.fst := by
  change (0:ℝ)*b.snd + a*b.fst = _
  ring

def linearTerm (x u : ι → P) (y : P) (s : ι → ℝ) (i j h : ι) :=
  (s i * wedge (x i-y) (u i)) * wedge (x j-y) (x h-y)

lemma derivative (p : AtPivot x z y s) (adm : admissible x z u) (i j h : ι) :
    linearTerm x u y s i j h + linearTerm x u y s j h i +
      linearTerm x u y s h i j = 0 := by
  have e := adm i j h
  rw [move_origin _ _ (fixedPt y),at_motion p,at_motion p,at_motion p] at e
  apply_fun TrivSqZeroExt.snd at e
  rw [snd_add,snd_add,infinitesimal,infinitesimal,infinitesimal] at e
  change s i * wedge (x i-z i) (u i) * wedge (x j-z j) (x h-z h) +
    s j * wedge (x j-z j) (u j) * wedge (x h-z h) (x i-z i) +
    s h * wedge (x h-z h) (u h) * wedge (x i-z i) (x j-z j) = 0 at e
  unfold linearTerm
  rw [(p i).1,(p j).1,(p h).1]
  simp only [wedge_smul,wedge_smul']
  linear_combination (1-s i)*(1-s j)*(1-s h) * e

def ray (x u v : ι → P) (y : P) (i : ι) : P :=
  (wedge (x i-y) (u i), wedge (x i-y) (v i))

lemma proportional (p : AtPivot x z y s) (a : admissible x z u) (b : admissible x z v)
    (i j h : ι) :
    (s j * wedge (ray x u v y i) (ray x u v y j)) * wedge (x i-y) (x h-y) =
    (s h * wedge (ray x u v y i) (ray x u v y h)) * wedge (x i-y) (x j-y) := by
  have du := derivative p a i j h
  have dv := derivative p b i j h
  unfold linearTerm at du dv
  rw [wedge_swap (x h-y) (x i-y)] at du dv
  change (s j * (wedge (x i-y) (u i)*wedge (x j-y) (v j) -
      wedge (x i-y) (v i)*wedge (x j-y) (u j))) * _ =
    (s h * (wedge (x i-y) (u i)*wedge (x h-y) (v h) -
      wedge (x i-y) (v i)*wedge (x h-y) (u h))) * _
  linear_combination wedge (x i-y) (v i)*du - wedge (x i-y) (u i)*dv

end
end OrchardRoots.Motion

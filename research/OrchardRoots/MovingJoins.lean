import AvoidCurve

/-!
# First-order motions that keep fixed joins concurrent

For each fixed number of opposite lists and each slot there is a single
bounded-degree exceptional curve. Outside that curve we can give this slot
any prescribed velocity and move the rest of its list to keep all
concurrence equations true to first order. The other lists remain fixed.
-/

namespace OrchardRoots.Motion
open Filter TrivSqZeroExt MvPolynomial
open scoped Classical
noncomputable section

abbrev Pt (R : Type*) := R × R
abbrev P := Pt ℝ
abbrev D := Dual ℝ

variable {ι : Type} {R S : Type*} [CommRing R] [CommRing S]

def wedge (v w : Pt R) := v.1*w.2-v.2*w.1

def trio (x z : ι → Pt R) (i j h : ι) :=
  wedge (x i) (z i) * wedge (x j - z j) (x h - z h) +
  wedge (x j) (z j) * wedge (x h - z h) (x i - z i) +
  wedge (x h) (z h) * wedge (x i - z i) (x j - z j)

def perspective (x z : ι → Pt R) := ∀ i j h, trio x z i j h = 0

def moving (x u : ι → P) (i : ι) : Pt D :=
  (((x i).1,(u i).1), ((x i).2,(u i).2))

def admissible (x z u : ι → P) : Prop := perspective (moving x u) (moving z 0)

def atPt (x : P) : Fin 2 → ℝ := ![x.1,x.2]

def onPt (f : R →+* S) (x : ι → Pt R) (i : ι) : Pt S :=
  (f (x i).1, f (x i).2)

lemma trio_map (f : R →+* S) (x z : ι → Pt R) (i j h : ι) :
    trio (onPt f x) (onPt f z) i j h = f (trio x z i j h) := by
  simp [trio, wedge, onPt]

lemma perspective_map (f : R →+* S) {x z : ι → Pt R} (e : perspective x z) :
    perspective (onPt f x) (onPt f z) := by
  intro i j h
  rw [trio_map, e i j h, map_zero]

def sampled (x : Tests → ι → P) (i : ι) : Pt Limit :=
  (sample fun s => (x s i).1, sample fun s => (x s i).2)

lemma sampled_eq (x z : Tests → ι → P) (i j h : ι) :
    trio (sampled x) (sampled z) i j h = sample (fun s => trio (x s) (z s) i j h) :=
  rfl

def joined (x : Tests → D) : Dual Limit :=
  (sample (fun s => (x s).fst),sample (fun s => (x s).snd))

lemma joined_mul (x y : Tests → D) : joined (fun s => x s * y s) = joined x * joined y := rfl
lemma joined_add (x y : Tests → D) : joined (fun s => x s + y s) = joined x + joined y := rfl
lemma joined_sub (x y : Tests → D) : joined (fun s => x s - y s) = joined x - joined y := rfl

lemma joined_zero {x : Tests → D} (hz : joined x = 0) :
    ∀ᶠ s in along, x s = 0 := by
  have a : ∀ᶠ s in along, (x s).fst = 0 := (Germ.coe_eq (g := fun _ => 0)).mp
    (congrArg TrivSqZeroExt.fst hz)
  have b : ∀ᶠ s in along, (x s).snd = 0 := (Germ.coe_eq (g := fun _ => 0)).mp
    (congrArg TrivSqZeroExt.snd hz)
  filter_upwards [a,b] with s ha hb
  exact TrivSqZeroExt.ext ha hb

def row (x u : Tests → ι → P) (i : ι) : Pt (Dual Limit) :=
  (((sampled x i).1,(sampled u i).1), ((sampled x i).2,(sampled u i).2))

lemma joined_trio (x z u : Tests → ι → P) (i j h : ι) :
    trio (row x u) (row z 0) i j h =
      joined (fun s => trio (moving (x s) (u s)) (moving (z s) 0) i j h) := rfl

lemma param_eq (f : Limit →+* Dual Limit)
    (hf : ∀ a : Limit, (f a).fst = a)
    (hc : ∀ b : ↥coeffField, (f (algebraMap (↥coeffField) Limit b)).snd = 0)
    (z : ℕ → ι → P) :
    onPt f (sampled (z ∘ cost)) = row (z ∘ cost) 0 := by
  funext i
  refine Prod.ext (TrivSqZeroExt.ext (hf _) ?_) (TrivSqZeroExt.ext (hf _) ?_)
  · exact hc (param fun n => (z n i).1)
  · exact hc (param fun n => (z n i).2)

lemma representative (f : Limit →+* Dual Limit)
    (hf : ∀ a : Limit, (f a).fst = a) (x : Tests → ι → P) :
    ∃ u, onPt f (sampled x) = row x u := by
  have exists_rep (a : Limit) : ∃ g : Tests → ℝ, a = sample g :=
    Germ.inductionOn a fun g => ⟨g,rfl⟩
  choose g hg using exists_rep
  refine ⟨fun s i => (g (f (sampled x i).1).snd s, g (f (sampled x i).2).snd s),?_⟩
  funext i
  exact Prod.ext (TrivSqZeroExt.ext (hf _) (hg _)) (TrivSqZeroExt.ext (hf _) (hg _))

variable {J : Type}

def stuck (z : J → ι → P) (i : ι) (x : ι → P) :=
  (∀ b, perspective x (z b)) ∧ ∃ v : P, ∀ u : ι → P, u i = v → ¬ ∀ b, admissible x (z b) u

lemma pass_joins [Finite ι] [Finite J] (x : Tests → ι → P) (z : ℕ → J → ι → P)
    (hx : ∀ s b, perspective (x s) (z (cost s) b))
    (f : Limit →+* Dual Limit) (hf : ∀ a : Limit, (f a).fst = a)
    (hc : ∀ b : ↥coeffField, (f (algebraMap (↥coeffField) Limit b)).snd = 0)
    (u : Tests → ι → P) (hu : onPt f (sampled x) = row x u) :
    ∀ᶠ s in along, ∀ b, admissible (x s) (z (cost s) b) (u s) := by
  refine eventually_all.mpr fun b => ?_
  let w : ℕ → ι → P := fun n => z n b
  have hp : perspective (sampled x) (sampled (w ∘ cost)) := by
    intro i j h
    rw [sampled_eq]
    apply (Germ.coe_eq (g := fun _ => 0)).mpr
    exact Eventually.of_forall fun s => hx s b i j h
  have hy := perspective_map f hp
  rw [hu,param_eq f hf hc w] at hy
  unfold admissible perspective
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h => ?_
  exact joined_zero ((joined_trio x (w ∘ cost) u i j h).symm.trans (hy i j h))

theorem exceptional_curve [Finite ι] (J : Type) [Finite J] (i : ι) :
    ∃ d : ℕ, ∀ z : J → ι → P, ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ x, stuck z i x → eval (atPt (x i)) F = 0 := by
  by_contra! bad
  choose z esc using bad
  obtain ⟨x,hx,g⟩ := generic (fun n => {x | stuck (z n) i x}) (fun x => atPt (x i)) esc
  change ∀ s, stuck (z (cost s)) i (x s) at hx
  choose v hv using fun s => (hx s).2
  obtain ⟨f,hf,hc,e⟩ := free_motion g (fun j => sample fun s => atPt (v s) j)
  obtain ⟨u,hu⟩ := representative f hf x
  have eq : sampled u i = (sample (fun s => (v s).1),sample (fun s => (v s).2)) := by
    have a := congrArg (fun p => (p i).1.snd) hu
    have b := congrArg (fun p => (p i).2.snd) hu
    exact Prod.ext (a.symm.trans (e 0)) (b.symm.trans (e 1))
  have ev : ∀ᶠ s in along, u s i = v s := by
    have e1 : ∀ᶠ s in along, (u s i).1 = (v s).1 := Germ.coe_eq.mp (congrArg Prod.fst eq)
    have e2 : ∀ᶠ s in along, (u s i).2 = (v s).2 := Germ.coe_eq.mp (congrArg Prod.snd eq)
    filter_upwards [e1,e2] with s h1 h2
    exact Prod.ext h1 h2
  obtain ⟨s,hs,h⟩ := (ev.and (pass_joins x z (fun s => (hx s).1) f hf hc u hu)).exists
  exact hv s _ hs h

end
end OrchardRoots.Motion

#print axioms OrchardRoots.Motion.exceptional_curve

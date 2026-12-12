import AngularPrediction
import Completion
import Physical

/-!
# Seven distinct four-point lines through the same chosen mark
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

variable {f : Fin 7 → Line → Line}

structure Trio (S : Finset ℝ²) (T : Finset Line) (y x z : Line → ℝ²) : Prop where
  sub : ∀ l ∈ T, l ∈ four S
  pivot : Marked S T y
  first : Marked S T x
  last : Marked S T z
  xy : ∀ l ∈ T, x l ≠ y l
  zy : ∀ l ∈ T, z l ≠ y l
  xz : ∀ l ∈ T, x l ≠ z l

lemma Trio.unique (o : Trio S T y x z) (l : L ∈ T) (q : M ∈ T)
    (a : x L = x M) (b : z L = z M) : L = M :=
  (line_through (o.sub _ l) (o.first _ l).2 (o.last _ l).2 (o.xz _ l)).symm.trans
    (by rw [a,b];exact line_through (o.sub _ q) (o.first _ q).2 (o.last _ q).2 (o.xz _ q))

lemma Trio.separate (o : Trio S T y x z) (l : L ∈ T) (q : M ∈ T)
    (e : y L = y M) (ne : L ≠ M) :
    Motion.wedge (chart (x L) - chart (y L)) (chart (x M) - chart (y L)) ≠ 0 := by
  intro zero
  have onL : x M ∈ L := by
    refine Balance.on_det_zero (o.sub _ l) (o.pivot _ l).2 (o.first _ l).2 (o.xy _ l).symm ?_
    simp only [Balance.det3,Balance.area,Motion.wedge,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination zero
  exact ne ((line_through (o.sub _ l) onL (o.pivot _ l).2 (by rw [e];exact o.xy _ q)).symm.trans
    (by rw [e];exact line_through (o.sub _ q) (o.first _ q).2 (o.pivot _ q).2 (o.xy _ q)))

structure Bundle (T D : Finset Line) (y : Line → ℝ²) (f : Fin 7 → Line → Line) : Prop where
  inside : ∀ i, ∀ a ∈ D, f i a ∈ T
  same : ∀ a ∈ D, ∀ i, y (f i a) = y a
  sep : ∀ a ∈ D, Function.Injective (fun i => f i a)
  exactID : ∀ i, Set.InjOn (f i) (↑D)

lemma Bundle.restrict (b : Bundle T D y f) (d : U ⊆ D) : Bundle T U y f :=
  ⟨fun i a h => b.inside i a (d h),fun a h => b.same a (d h),
    fun a h => b.sep a (d h),fun i => (b.exactID i).mono d⟩

def tracks (x : Line → ℝ²) (f : Fin 7 → Line → Line) (a : Line) (i : Fin 7) :=
  chart (x (f i a))

def Locked (D : Finset Line) (x : Line → ℝ²) (f : Fin 7 → Line → Line) :=
  ∀ i : Fin 7, ∀ a ∈ D, ∀ b ∈ D, x (f 0 a) = x (f 0 b) ↔ x (f i a) = x (f i b)

lemma Locked.same (t : Locked D x f) (a) (ha : a ∈ D) (b) (hb : b ∈ D)
    (i) (e : tracks x f a i = tracks x f b i) : tracks x f a = tracks x f b :=
  funext fun j => congrArg chart ((t j a ha b hb).mp ((t i a ha b hb).mpr (chart.injective e)))

theorem bundle_table (o : Trio S T y x z) (b : Bundle T D y f)
    (left : Locked D x f) (right : Locked D z f) :
    ∃ s, Motion.Table (S.image chart) D (tracks x f) (tracks z f) (chart ∘ y) s ∧
      ∀ a ∈ D, Local.Fourth S (Cross.atSlot (tracks x f) (tracks z f) (chart ∘ y) 0 a) := by
  have coef (a) (ha : a ∈ D) (i) :
      ∃ t : ℝ, t ≠ 0 ∧ 1-t ≠ 0 ∧
        tracks x f a i-chart (y a) = (1-t) • (tracks x f a i-tracks z f a i) ∧
        tracks z f a i-chart (y a) = (-t) • (tracks x f a i-tracks z f a i) := by
    have q := b.inside i a ha
    rw [←b.same a ha i]
    refine Motion.coefficient (chart.injective.ne (o.xy _ q)) (chart.injective.ne (o.zy _ q))
      (line_chart ?_)
    rw [line_through (o.sub _ q) (o.last _ q).2 (o.first _ q).2 (o.xz _ q).symm]
    exact (o.pivot _ q).2
  choose! s c using coef
  have mem (a) (ha : a ∈ D) : y a ∈ S ∧ y a ∈ f 0 a := by
    rw [←b.same a ha 0]
    exact o.pivot _ (b.inside 0 a ha)
  refine ⟨s,⟨fun a ha i => mem_image_of_mem _ (o.first _ (b.inside i a ha)).1,
    fun a ha i => mem_image_of_mem _ (o.last _ (b.inside i a ha)).1,
    fun a ha => mem_image_of_mem _ (mem a ha).1,?_,left.same,right.same,?_,?_⟩,?_⟩
  · intro a ha
    refine ⟨fun i => (c a ha i).2.2,fun i => (c a ha i).1,fun i => (c a ha i).2.1,?_⟩
    intro i j ij
    change Motion.wedge (_ - chart (y a)) (_ - chart (y a)) ≠ 0
    rw [←b.same a ha i]
    exact o.separate (b.inside i a ha) (b.inside j a ha)
      ((b.same a ha i).trans (b.same a ha j).symm) ((b.sep a ha).ne ij)
  · intro a ha d hd e r
    exact b.exactID 0 ha hd (o.unique (b.inside 0 a ha) (b.inside 0 d hd)
      (chart.injective (congrFun e 0)) (chart.injective (congrFun r 0)))
  · intro a ha d hd e r
    have one := b.inside 0 a ha
    have two := b.inside 0 d hd
    have h : x (f 0 a) = x (f 0 d) := chart.injective (congrFun e 0)
    have g := (b.same a ha 0).trans ((chart.injective r).trans (b.same d hd 0).symm)
    apply b.exactID 0 ha hd
    rw [←line_through (o.sub _ one) (o.first _ one).2 (o.pivot _ one).2 (o.xy _ one),h,g]
    exact line_through (o.sub _ two) (o.first _ two).2 (o.pivot _ two).2 (o.xy _ two)
  intro a ha
  have one := b.inside 0 a ha
  simp only [Local.Fourth,Local.parent,Cross.atSlot,tracks,Function.comp_apply,
    LinearEquiv.symm_apply_apply,b.same a ha 0 |>.symm]
  exact ⟨(o.first _ one).1,(o.pivot _ one).1,
    by rw [line_through (o.sub _ one) (o.first _ one).2 (o.pivot _ one).2 (o.xy _ one)]
       exact o.sub _ one⟩

end
end OrchardRoots.History

#print axioms OrchardRoots.History.bundle_table

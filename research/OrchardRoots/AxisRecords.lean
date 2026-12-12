import PencilWeights

/-!
# Retaining the original record IDs in the three-position argument
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}
variable {g : Pencil} {A : Finset P} {y : I → P} {T U : Finset I}

def Consistent (T : Finset I) (x : I → Axis) :=
  ∀ i ∈ T, ∀ j ∈ T, (x i).base = (x j).base → x i = x j

structure Records (A : Finset P) (T : Finset I) (x z : I → Axis) (y : I → P) : Prop where
  mx : ∀ i ∈ T, (x i).base ∈ A
  mz : ∀ i ∈ T, (z i).base ∈ A
  my : ∀ i ∈ T, y i ∈ A
  first : ∀ i ∈ T, (x i).good
  last : ∀ i ∈ T, (z i).good
  cx : Consistent T x
  cz : Consistent T z
  pair : ∀ i ∈ T, ∀ j ∈ T, x i = x j → z i = z j → i = j
  join : ∀ i ∈ T, ∃ r, Cell (x i).row (z i).row (y i) r

lemma Consistent.count (c : Consistent T x) (mx : ∀ i ∈ T, (x i).base ∈ A) :
    (T.image x).card ≤ A.card := by
  refine card_le_card_of_injOn Axis.base ?_ ?_
  · intro _ hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mx i hi
  intro _ hv _ hu e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  exact c _ hi _ hj e

lemma Records.sub (o : Records A T x z y) (u : U ⊆ T) : Records A U x z y :=
  ⟨fun _ m => o.mx _ (u m),fun _ m => o.mz _ (u m),fun _ m => o.my _ (u m),
    fun _ m => o.first _ (u m),fun _ m => o.last _ (u m),
    fun _ m _ r => o.cx _ (u m) _ (u r),fun _ m _ r => o.cz _ (u m) _ (u r),
    fun _ m _ r => o.pair _ (u m) _ (u r),fun _ m => o.join _ (u m)⟩

lemma Records.relation (o : Records A T x z y) (i : I) (hi : i ∈ T) :
    meet (x i) (z i) = 0 := by
  obtain ⟨_,c⟩ := o.join _ hi
  rw [←trio_meet]
  exact c.on.perspective ..

lemma Records.ne (o : Records A T x z y) (i : I) (hi : i ∈ T) :
    (x i).base ≠ (z i).base := by
  obtain ⟨_,c⟩ := o.join _ hi
  exact c.separated (show (0:Fin 3) ≠ 1 by decide)

def cost (g : Pencil) (a : Axis) := if wt g a = 0 then (1:ℝ) else wt g a

lemma label_weight (c : Consistent T x) (g : Pencil) :
    ∃ f : P → ℝ, (∀ p, f p ≠ 0) ∧
      ∀ i ∈ T, wt g (x i) ≠ 0 → f (x i).base = wt g (x i) := by
  let b := fun i : T => (x i).base
  let f := fun i : T => cost g (x i)
  let u : P → ℝ := Function.extend b f (fun _ => 1)
  have val (i : T) : u (b i) = cost g (x i) := by
    unfold u Function.extend
    split
    · rename_i e
      exact congrArg (cost g) (c _ e.choose.property _ i.property e.choose_spec)
    · rename_i no
      exact (no ⟨i,rfl⟩).elim
  refine ⟨u,?_,?_⟩
  · intro p
    by_cases h : ∃ i, b i = p
    · obtain ⟨i,rfl⟩ := h
      rw [val,cost]
      split
      · exact one_ne_zero
      assumption
    rw [show u p = 1 from Function.extend_apply' f (fun _ => (1:ℝ)) p h]
    exact one_ne_zero
  intro i hi h
  exact (val ⟨i,hi⟩).trans (if_neg h)

theorem Records.pencil_bound (o : Records A T x z y)
    (l : ∀ i ∈ T, g.carries (x i)) (r : ∀ i ∈ T, g.holds (z i)) :
    ∃ f h : P → ℝ, (∀ p, f p ≠ 0) ∧ (∀ p, h p ≠ 0) ∧
      T.card ≤ (Spatial.agreements A f h).card := by
  obtain ⟨f,nf,ef⟩ := label_weight o.cx g
  obtain ⟨h,nh,eh⟩ := label_weight o.cz g
  refine ⟨f,h,nf,nh,card_le_card_of_injOn (fun i => ((x i).base,(z i).base)) ?_ ?_⟩
  · intro i hi
    obtain ⟨_,c⟩ := o.join i hi
    obtain ⟨n,m,e⟩ := pencil_weights c (o.first _ hi) (o.last _ hi) (l i hi) (r i hi)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨o.mx _ hi,o.mz _ hi⟩,o.ne _ hi,y i,o.my _ hi,?_⟩
    dsimp only
    rw [ef i hi n,eh i hi m]
    exact e
  intro i hi j hj e
  exact o.pair _ hi _ hj (o.cx _ hi _ hj (Prod.mk.inj e).1) (o.cz _ hi _ hj (Prod.mk.inj e).2)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.Records.pencil_bound

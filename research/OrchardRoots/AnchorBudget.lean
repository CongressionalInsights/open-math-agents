import Mathlib

/-! The exact-anchor information inequality for a finite table of row IDs.
All sums are unnormalized, with one summand per original ID. No limiting
arguments or independence assumptions are used. -/
namespace OrchardRoots.AnchorBudget
open Finset Real
open scoped Classical
noncomputable section
variable {I X Y Z A B C : Type*}

def slice (s : Finset I) (x : I → X) (u : X) : Finset I :=
  s.filter (fun i => x i = u)

def count (s : Finset I) (x : I → X) (i : I) : ℝ :=
  ((slice s x (x i)).card : ℝ)

def pair (x : I → X) (y : I → Y) (i : I) := (x i,y i)

lemma cp {i : I} {s : Finset I} (hi : i ∈ s) (x : I → X) :
    0 < count s x i := by
  have hh : i ∈ slice s x (x i) := mem_filter.mpr ⟨hi,rfl⟩
  unfold count
  exact_mod_cast card_pos.mpr ⟨i,hh⟩

lemma split_slice (s : Finset I) (x : I → X) (y : I → Y) (u : X) (v : Y) :
    slice s (pair x y) (u,v) = slice (slice s x u) y v := by
  ext i
  simp [slice,pair,and_assoc]

/-- Sum the ratio of two cell counts over the smaller table. Only
labels present in the smaller table contribute. -/
lemma ratio_sum (s t : Finset I) (y : I → Y) :
    ∑ i ∈ s, count t y i / count s y i ≤ (t.card : ℝ) := by
  let vals := s.image y
  have hm : Set.MapsTo y (s : Set I) (vals : Set Y) := fun _ hi => mem_image_of_mem _ hi
  calc
    _ = ∑ b ∈ vals, ∑ i ∈ slice s y b, count t y i / count s y i :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ = ∑ b ∈ vals, ((slice t y b).card : ℝ) := by
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨j,hj,eq⟩ := mem_image.mp hb
      have hn : 0 < ((slice s y b).card : ℝ) := by
        subst b
        exact cp hj y
      calc
        _ = ∑ _i ∈ slice s y b, ((slice t y b).card : ℝ) / ((slice s y b).card : ℝ) := by
          refine sum_congr rfl fun i hi => ?_
          simp only [count, (mem_filter.mp hi).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
    _ = ∑ i ∈ t with y i ∈ vals, (1:ℝ) := by
      have hh : Set.MapsTo y ((t.filter (fun i => y i ∈ vals)) : Set I) (vals : Set Y) :=
        fun _ hi => (mem_filter.mp hi).2
      rw [← sum_fiberwise_of_maps_to hh]
      refine sum_congr rfl fun b hb => ?_
      have he : (t.filter (fun i => y i ∈ vals)).filter (fun i => y i = b) =
          slice t y b := by
        ext i
        simp only [mem_filter,slice]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hb⟩,h.2⟩⟩
      simp [he]
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_filter_le t _

/-- Conditional mutual information with the conditioning label determined
by the first coordinate, as a sum of logarithms of empirical counts. -/
theorem conditional (s : Finset I) (x : I → X) (y : I → Y) (f : X → Z) :
    0 ≤ ∑ i ∈ s, (log (count s (f ∘ x) i) + log (count s (pair x y) i)
      - log (count s x i) - log (count s (pair (f ∘ x) y) i)) := by
  let z := f ∘ x
  let R (i : I) := (count s x i / count s z i) *
    (count s (pair z y) i / count s (pair x y) i)
  have hr : ∑ i ∈ s, R i ≤ (s.card : ℝ) := by
    have hm : Set.MapsTo x (s : Set I) (s.image x : Set X) := fun _ hi => mem_image_of_mem _ hi
    suffices ∑ i ∈ s, R i ≤ ∑ _i ∈ s, (1:ℝ) by simpa using this
    rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))]
    refine sum_le_sum fun u hu => ?_
    let d := slice s x u
    let e := slice s z (f u)
    obtain ⟨j,hj,he⟩ := mem_image.mp hu
    have hp : 0 < (e.card : ℝ) := by
      have ej : j ∈ e := mem_filter.mpr ⟨hj, congrArg f he⟩
      exact_mod_cast card_pos.mpr ⟨j,ej⟩
    change ∑ i ∈ d, R i ≤ ∑ _ ∈ d, (1:ℝ)
    calc
      _ = (d.card : ℝ) / e.card * ∑ i ∈ d, count e y i / count d y i := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have ex : x i = u := (mem_filter.mp hi).2
        have ez : z i = f u := congrArg f ex
        simp only [R,count,show pair z y i = (z i,y i) from rfl,
          show pair x y i = (x i,y i) from rfl,ez,ex,split_slice]
        rfl
      _ ≤ (d.card : ℝ) / e.card * e.card :=
        mul_le_mul_of_nonneg_left (ratio_sum d e y) (by positivity)
      _ = _ := by rw [div_mul_cancel₀ _ hp.ne']; simp
  calc
    _ ≤ ∑ i ∈ s, (1-R i) := by rw [sum_sub_distrib]; simpa using hr
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have a := cp hi x
      have b := cp hi z
      have c := cp hi (pair z y)
      have d := cp hi (pair x y)
      have h := Real.log_le_sub_one_of_pos (show 0 < R i from
        mul_pos (div_pos a b) (div_pos c d))
      unfold R at h ⊢
      rw [Real.log_mul (div_pos a b).ne' (div_pos c d).ne', Real.log_div a.ne' b.ne',
        Real.log_div c.ne' d.ne'] at h
      change 1 - _ ≤ log (count s z i) + log (count s (pair x y) i)
        - log (count s x i) - log (count s (pair z y) i)
      linarith

/-- The full child c determines both projected labels. On an actual
pair-injective line table the first two terms on the right are the
parent information minus expected child information. -/
theorem anchored (s : Finset I) (x : I → X) (y : I → Y) (c : I → C)
    (f : X → A) (g : Y → B) (proj : C → B)
    (hb : ∀ i ∈ s, proj (c i) = g (y i)) :
    let a := f ∘ x
    let b := g ∘ y
    (∑ i ∈ s, (log (count s (pair a b) i) + log s.card -
      log (count s a i) - log (count s b i))) ≤
    ∑ i ∈ s, ((log s.card - log (count s x i) - log (count s y i)) -
      (log (count s c i) - log (count s (pair x c) i) - log (count s (pair y c) i)) +
      (log (count s (pair x b) i) - log (count s (pair x c) i))) := by
  dsimp only
  have h := add_nonneg (conditional s x (g ∘ y) f) (conditional s y c g)
  have equal : ∀ i ∈ s, count s (pair (g ∘ y) c) i = count s c i := by
    intro i hi
    have e : slice s (pair (g ∘ y) c) (pair (g ∘ y) c i) = slice s c (c i) := by
      ext j
      simp only [slice,mem_filter,pair,Prod.mk.injEq,Function.comp_apply]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(hb j h.1).symm.trans
        ((congrArg proj h.2).trans (hb i hi)),h.2⟩⟩
    unfold count
    rw [e]
  have tot : ∑ i ∈ s, log (count s (pair (g ∘ y) c) i) = ∑ i ∈ s, log (count s c i) :=
    sum_congr rfl fun i hi => congrArg Real.log (equal i hi)
  simp only [sum_add_distrib,sum_sub_distrib,tot] at h ⊢
  linarith only [h]
/-- Unnormalized pair information for a pair-injective table. -/
def pot (s : Finset I) (x : I → X) (y : I → Y) : ℝ :=
  ∑ i ∈ s, (log s.card - log (count s x i) - log (count s y i))

theorem pot_nonneg (s : Finset I) (x : I → X) (y : I → Y)
    (unique : Set.InjOn (pair x y) (s : Set I)) : 0 ≤ pot s x y := by
  refine (conditional s x y (fun _ => ())).trans_eq ?_
  refine sum_congr rfl fun i hi => ?_
  have one : slice s (pair x y) (pair x y i) = {i} := by
    ext j
    simp only [slice,mem_filter,mem_singleton]
    exact ⟨fun h => unique h.1 hi h.2,fun h => h.symm ▸ And.intro hi rfl⟩
  have h1 : count s (pair x y) i = 1 := by simp [count,one]
  rw [h1]
  simp [count,slice,pair]

/-- Entropy of a mark taking at most n values, in count form. -/
theorem marginal_max (s : Finset I) (x : I → X) (n : ℝ)
    (hn : 0 < n) (h : ((s.image x).card : ℝ) ≤ n) :
    ∑ i ∈ s, (log s.card - log n - log (count s x i)) ≤ 0 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  have hm : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have invsum : (∑ i ∈ s, 1 / count s x i) = ((s.image x).card : ℝ) := by
    have maps : Set.MapsTo x (s : Set I) (s.image x : Set X) := fun _ hi => mem_image_of_mem _ hi
    rw [← sum_fiberwise_of_maps_to maps]
    calc
      _ = ∑ _ ∈ s.image x, (1:ℝ) := by
        refine sum_congr rfl fun u hu => ?_
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
        calc
          _ = ∑ _ ∈ slice s x (x j), (1:ℝ) / count s x j := by
            refine sum_congr rfl fun i hi => ?_
            simp only [count,(mem_filter.mp hi).2]
          _ = 1 := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_div_cancel₀ _ (cp hj x).ne'
      _ = _ := by simp
  calc
    _ ≤ ∑ i ∈ s, ((s.card : ℝ) / n * (1 / count s x i) - 1) := by
      refine sum_le_sum fun i hi => ?_
      have a := cp hi x
      have l := Real.log_le_sub_one_of_pos (div_pos (div_pos hm hn) a)
      rwa [log_div (div_pos hm hn).ne' a.ne', log_div hm.ne' hn.ne', div_eq_mul_one_div _ (count s x i)] at l
    _ ≤ 0 := by
      rw [sum_sub_distrib, ← mul_sum, invsum, sum_const,nsmul_eq_mul,mul_one]
      have := mul_le_mul_of_nonneg_left h (div_pos hm hn).le
      rw [div_mul_cancel₀ _ hn.ne'] at this
      exact sub_nonpos.mpr this

theorem pot_max (s : Finset I) (x : I → X) (y : I → Y) (n : ℝ) (hn : 0 < n)
    (hx : ((s.image x).card : ℝ) ≤ n) (hy : ((s.image y).card : ℝ) ≤ n) :
    pot s x y ≤ s.card * (2 * log n - log s.card) := by
  have h := add_nonpos (marginal_max s x n hn hx) (marginal_max s y n hn hy)
  simp only [pot, sum_sub_distrib,sum_const,nsmul_eq_mul] at h ⊢
  linarith only [h]

private lemma pair_slice (s : Finset I) (c : I → C) (d : C) (i : I) (e : c i = d) (w : I → X) : slice s (pair w c) (pair w c i) =
      slice (slice s c d) w (w i) := by
    ext j
    simp [slice,pair,e,and_assoc,and_comm]

/-- Sum child potentials on their own original IDs. -/
theorem children (s : Finset I) (x : I → X) (y : I → Y) (c : I → C) :
    ∑ d ∈ s.image c, pot (slice s c d) x y =
    ∑ i ∈ s, (log (count s c i) - log (count s (pair x c) i) - log (count s (pair y c) i)) := by
  have hm : Set.MapsTo c (s : Set I) (s.image c : Set C) := fun _ hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun d _ => ?_
  refine sum_congr rfl fun i hi => ?_
  have e : c i = d := (mem_filter.mp hi).2
  simp only [count,pair_slice s c d i e,e]

/-- The full one-step inequality in terms of parent and child potentials.
The final term compares counts for the exact anchor and projected partner
against counts for the same exact anchor and full child. -/
theorem step (s : Finset I) (x : I → X) (y : I → Y) (c : I → C)
    (f : X → A) (g : Y → B) (proj : C → B)
    (hb : ∀ i ∈ s, proj (c i) = g (y i)) :
    let a := f ∘ x
    let b := g ∘ y
    (∑ i ∈ s, (log (count s (pair a b) i) + log s.card -
      log (count s a i) - log (count s b i))) ≤
    pot s x y - (∑ d ∈ s.image c, pot (slice s c d) x y) +
      ∑ i ∈ s, (log (count s (pair x b) i) - log (count s (pair x c) i)) := by
  dsimp only
  rw [children,pot,← sum_sub_distrib, ← sum_add_distrib]
  exact anchored s x y c f g proj hb

#print axioms ratio_sum
#print axioms conditional
#print axioms pot_nonneg
#print axioms pot_max
#print axioms step
end
end OrchardRoots.AnchorBudget

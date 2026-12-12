import Mathlib

/-!
# Shallow crossings on a fixed wire
-/

namespace OrchardRoots.Zone
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {A B H L R U V : Finset α} {𝓑 : Finset (Finset α)}
  {p q a b : α} {s t r w : ℝ} {m k d : ℕ}


structure Wires (α : Type) where
  speed : α → ℝ
  offset : α → ℝ

namespace Wires

def value (f : Wires α) (p : α) (s : ℝ) := f.offset p + s * f.speed p

def below (f : Wires α) (B : Finset α) (s h : ℝ) :=
  B.filter fun p => f.value p s ≤ h

def Small (f : Wires α) (B : Finset α) (k : ℕ) (p q : α) (s : ℝ) : Prop :=
  p ∈ B ∧ q ∈ B ∧ p ≠ q ∧ f.value p s = f.value q s ∧
    (f.below B s (f.value p s)).card ≤ k

def Hit (f : Wires α) (B : Finset α) (k : ℕ) (p q : α) : Prop :=
  ∃ s, f.Small B k p q s

variable {f : Wires α}

lemma below_mono (f : Wires α) (ba : B ⊆ A) (s h : ℝ) :
    f.below B s h ⊆ f.below A s h := filter_subset_filter _ ba

lemma Small.flip (e : f.Small B k p q s) : f.Small B k q p s :=
  ⟨e.2.1,e.1,Ne.symm e.2.2.1,e.2.2.2.1.symm,by
    rw [← e.2.2.2.1]
    exact e.2.2.2.2⟩

lemma Hit.flip (e : f.Hit B k p q) : f.Hit B k q p := by
  obtain ⟨_,g⟩ := e
  exact ⟨_,g.flip⟩

lemma Hit.restrict (e : f.Hit A k p q) (ba : B ⊆ A) (hp : p ∈ B) (hq : q ∈ B) :
    f.Hit B k p q := by
  obtain ⟨s,u⟩ := e
  exact ⟨s,hp,hq,u.2.2.1,u.2.2.2.1,(card_le_card (below_mono _ ba _ _)).trans u.2.2.2.2⟩

lemma before (u : f.speed p ≤ f.speed q) (e : f.value p s = f.value q s) (l : t ≤ s) :
    f.value q t ≤ f.value p t := by
  unfold value at *
  nlinarith only [e,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]

lemma after (u : f.speed q ≤ f.speed p) (e : f.value p s = f.value q s) (l : s ≤ t) :
    f.value q t ≤ f.value p t := by
  unfold value at *
  nlinarith only [e,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]

def meet (f : Wires α) (p q : α) := (f.offset q - f.offset p)/(f.speed p - f.speed q)

lemma meet_value (v : f.speed p ≠ f.speed q) :
    f.value p (f.meet p q) = f.value q (f.meet p q) := by
  have e : f.meet p q * (f.speed p - f.speed q) = f.offset q - f.offset p :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr v)
  unfold value
  linarith

lemma meet_unique (v : f.speed p ≠ f.speed q) (e : f.value p s = f.value q s) :
    f.meet p q = s := by
  unfold value at e
  exact (div_eq_iff (sub_ne_zero.mpr v)).mpr (by linarith)

lemma Hit.here (e : f.Hit B k p q) (u : Set.InjOn f.speed ↑B) :
    f.Small B k p q (f.meet p q) := by
  obtain ⟨s,l⟩ := e
  rwa [meet_unique (show f.speed p ≠ f.speed q from
    fun h => l.2.2.1 (u l.1 l.2.1 h)) l.2.2.2.1]

lemma at_most (u : Set.InjOn f.speed ↑B) (p : α) (k : ℕ) :
    (B.filter (f.Hit B k p)).card ≤ 2*k := by
  let X := B.filter (f.Hit B k p)
  let P := fun q => f.speed p ≤ f.speed q
  have small (q) (e : q ∈ X) := (mem_filter.mp e).2.here u
  have c : (X.filter P).card ≤ k := by
    rcases (X.filter P).eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,ha,best⟩ := exists_min_image _ (f.meet p) h
    have w := small _ (mem_filter.mp ha).1
    refine le_trans (card_le_card ?_) w.2.2.2.2
    intro q e
    obtain ⟨x,l⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨(mem_filter.mp x).1, before l (small _ x).2.2.2.1 (best _ e)⟩
  have d : (X.filter fun q => ¬ P q).card ≤ k := by
    rcases (X.filter fun q => ¬ P q).eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,ha,best⟩ := exists_max_image _ (f.meet p) h
    have w := small _ (mem_filter.mp ha).1
    refine le_trans (card_le_card ?_) w.2.2.2.2
    intro q e
    obtain ⟨x,l⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨(mem_filter.mp x).1, after (le_of_not_ge l) (small _ x).2.2.2.1 (best _ e)⟩
  have h : (X.filter P).card + (X.filter fun q => ¬ P q).card = X.card :=
    card_filter_add_card_filter_not P
  change X.card ≤ _
  omega

end Wires

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.Wires.at_most

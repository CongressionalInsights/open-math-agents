import MovingCut

/-!
# Tracking changes at two rank boundaries by a finite clock
-/

namespace OrchardRoots.Band
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Wires)
variable {α : Type} {A B F P Q R S T U V X Y Z : Finset α}
  {a b p q z : α} {k m n d D : ℕ} {𝓕 : Finset (Finset α)}
  {f : Wires α} {s t w r ρ : ℝ} {x y u : ℝ²}

open Zone (Cap Nested Covers)
open Zone.Wires
variable {I : Finset ℝ} {J L : Finset (α × α)}

open Belt (region dist flip triangle)
variable {i j l c h v : ℕ} {σ τ : ℝ}


lemma change (c : Cap f A 4) (a : p ∈ A) (i : ℕ)
    {I : Set ℝ} (h : IsPreconnected I) (s₁ : s ∈ I) (s₂ : t ∈ I)
    (m : p ∈ front f A i s) (n : p ∉ front f A i t) :
    ∃ u ∈ I, p ∈ boundary f A i u := by
  let U := {u : ℝ | i ≤ (above f A u p).card}
  let V := {u : ℝ | (others f A u p).card < i}
  have et : t ∈ U := le_of_not_gt fun g => n (mem_filter.mpr ⟨a,g⟩)
  have d (x) (e : x ∈ U) : x ∉ V :=
    not_lt_of_ge ((show i ≤ _ from e).trans (card_le_card above_others))
  by_contra! no
  have both : I ⊆ U ∪ V := by
    intro u e
    exact or_iff_not_imp_left.mpr fun r =>
      lt_of_not_ge fun g => no u e (meets_boundary c a (lt_of_not_ge r) g)
  have es : s ∈ V := (both s₁).resolve_left (not_le_of_gt (mem_filter.mp m).2)
  obtain ⟨w,_,u,v⟩ := h U V (open_above f A p i) (open_others f A p i) both ⟨t,s₂,et⟩ ⟨s,s₁,es⟩
  exact d w u v

lemma somewhere (c : Cap f A 4) (h : s ≤ t)
    (e : p ∈ front f A i s ∆ front f A i t) :
    ∃ u ∈ Set.Icc s t, p ∈ boundary f A i u := by
  rcases mem_symmDiff.mp e with ⟨u,v⟩|⟨u,v⟩
  · exact change c (mem_filter.mp u).1 i isPreconnected_Icc (Set.left_mem_Icc.mpr h)
      (Set.right_mem_Icc.mpr h) u v
  exact change c (mem_filter.mp u).1 i isPreconnected_Icc (Set.right_mem_Icc.mpr h)
    (Set.left_mem_Icc.mpr h) u v

def tick (f : Wires α) (A : Finset α) (i m : ℕ) (t : ℝ) :=
  boundary f A i t ∪ boundary f A (i-m) t

lemma tick_size (c : Cap f A 4) (i m : ℕ) (t : ℝ) :
    (tick f A i m t).card ≤ 16 :=
  (card_union_le ..).trans (Nat.add_le_add (boundary_size c ..) (boundary_size c ..))

def crossing (f : Wires α) (e : α × α) := f.meet e.1 e.2

def times (f : Wires α) (A : Finset α) (i m : ℕ) :=
  ((A ×ˢ A).image (crossing f)).filter fun t => (tick f A i m t).Nonempty

lemma time_of (u : Set.InjOn f.speed ↑A) (e : p ∈ tick f A i m t) :
    t ∈ times f A i m := by
  have al (k) (b : p ∈ boundary f A k t) : t ∈ (A ×ˢ A).image (crossing f) := by
    obtain ⟨j,_,_,q,r,n,w⟩ := mem_filter.mp b
    exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨j,r⟩,
      meet_unique (show f.speed p ≠ f.speed q from fun g => n (u j r g)) w⟩
  exact mem_filter.mpr ⟨(mem_union.mp e).elim (al i) (al (i-m)),p,e⟩

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.somewhere
#print axioms OrchardRoots.Band.tick_size
#print axioms OrchardRoots.Band.time_of

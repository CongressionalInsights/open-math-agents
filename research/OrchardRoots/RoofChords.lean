import RoofContacts

/-!
# Crossing chords and affine separators for nested chords
-/

namespace OrchardRoots.Roof
open Finset
open scoped Classical
noncomputable section


variable {α β : Type} {A B : Finset α} {T U V : Finset β}
  {p q z : α} {i j : β} {k m n d b D M J K : ℕ} {s t u v w h : ℝ}

variable {a c e : Ray} {O R : Finset Ray} {f : α → Ray} {x y : β → ℝ}


variable {H : ℝ → ℝ} {r σ τ : ℝ}

def Envelope (R : Finset Ray) (H : ℝ → ℝ) :=
  ∀ t, (∀ a ∈ R, H t ≤ read a t) ∧ ∃ a ∈ R, H t = read a t

lemma envelope_exists (r : R.Nonempty) : ∃ H, Envelope R H := by
  have one (t : ℝ) : ∃ h, (∀ a ∈ R, h ≤ read a t) ∧ ∃ a ∈ R, h = read a t := by
    obtain ⟨a,i,k⟩ := exists_min_image _ (fun z => read z t) r
    exact ⟨_,k,a,i,rfl⟩
  choose! H e using one
  exact ⟨H,e⟩

lemma at_edge (m : Envelope R H) (i : edge R a s) : read a s = H s := by
  obtain ⟨q,eq,h⟩ := (m s).2
  obtain ⟨r,er,k⟩ := i.2
  exact le_antisymm ((i.1 q eq).trans_eq h.symm) ((m s).1 r er |>.trans_eq k.symm)

def secant (H : ℝ → ℝ) (s t : ℝ) := through s (H s) t (H t)

lemma secant_inside (m : Envelope R H) (l : s < t) (b : s ≤ u) (d : u ≤ t) :
    read (secant H s t) u ≤ H u := by
  obtain ⟨q,eq,h⟩ := (m u).2
  rw [h]
  refine interpolate b d ?_ ?_
  · rw [secant,at_left]
    exact (m s).1 _ eq
  rw [secant,at_right l]
  exact (m t).1 _ eq

lemma secant_outside (m : Envelope R H) (l : s < t) (p : u ≤ s ∨ t ≤ u) :
    H u ≤ read (secant H s t) u := by
  have hs : read (secant H s t) s = H s := at_left ..
  have ht : read (secant H s t) t = H t := at_right l _ _
  rcases p with i|i
  · obtain ⟨a,e,f⟩ := (m s).2
    exact ((m u).1 a e).trans (outside l (hs.trans f) (ht.le.trans ((m t).1 a e)) i)
  obtain ⟨a,e,f⟩ := (m t).2
  exact ((m u).1 a e).trans (beyond l (hs.le.trans ((m s).1 a e)) (ht.trans f) i)

lemma cut_outer (m : Envelope R H) (l : s < t) (b : Span R a u v)
    (e : u ≤ s) (d : t ≤ v) (i : under R w (read a w)) :
    read a w ≤ read (secant H s t) w := by
  obtain ⟨x,y⟩ := (b.valid w).mp i
  exact interpolate x.le y.le
    ((at_edge m b.start).le.trans (secant_outside m l (.inl e)))
    ((at_edge m b.finish).le.trans (secant_outside m l (.inr d)))

lemma cut_inner (m : Envelope R H) (l : s < t) (b : Span R a u v)
    (e : s ≤ u) (d : v ≤ t) (i : under R w (read a w)) :
    read (secant H s t) w ≤ read a w := by
  obtain ⟨x,y⟩ := (b.valid w).mp i
  exact interpolate x.le y.le
    ((secant_inside m l e (b.lt.le.trans d)).trans_eq (at_edge m b.start).symm)
    ((secant_inside m l (e.trans b.lt.le) d).trans_eq (at_edge m b.finish).symm)

lemma crosses (i : Span R a s t) (j : Span R c u v)
    (su : s < u) (ut : u < t) (tv : t < v) :
    ∃ r, read a r = read c r ∧ under R r (read a r) := by
  obtain ⟨q,eq,n⟩ := j.start.2
  obtain ⟨p,ep,w⟩ := i.finish.2
  have l : read a u < read c u := ((i.valid u).mpr ⟨su,ut⟩ q eq).trans_eq n.symm
  have r : read c t < read a t := ((j.valid t).mpr ⟨ut,tv⟩ p ep).trans_eq w.symm
  obtain ⟨h,k,g,z⟩ := cross_between ut l r
  exact ⟨h,z.symm,(i.valid h).mpr ⟨su.trans k,g⟩⟩

end
end OrchardRoots.Roof

#print axioms OrchardRoots.Roof.cut_outer
#print axioms OrchardRoots.Roof.cut_inner
#print axioms OrchardRoots.Roof.crosses

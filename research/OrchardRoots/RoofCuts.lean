import RoofChords
import RoofBounds

/-!
# A short list of separating lines from chosen boundary times
-/

namespace OrchardRoots.Roof
open Finset
open scoped Classical
noncomputable section


variable {α β : Type} {A B : Finset α} {T U V : Finset β}
  {p q z : α} {i j : β} {k m n d b D M J K : ℕ} {s t u v w h : ℝ}

variable {a c e : Ray} {O R : Finset Ray} {f : α → Ray} {x y : β → ℝ}

variable {H L N : ℝ → ℝ} {r σ τ : ℝ}
variable {C I : Finset ℝ} {a₀ b₀ : α → ℝ} {g : ℝ → Ray}

def Apart (C : Finset ℝ) (s t : ℝ) :=
  (∃ u ∈ C, s ≤ u ∧ u < t) ∨ (∃ u ∈ C, t ≤ u ∧ u < s)

lemma Apart.flip (d : Apart C s t) : Apart C t s := d.symm

lemma Apart.ne (d : Apart C s t) : s ≠ t := by
  rcases d with ⟨_,_,e,g⟩|⟨_,_,e,g⟩
  · exact (e.trans_lt g).ne
  exact (e.trans_lt g).ne'

lemma Apart.cut (d : Apart C s t) (l : s < t) : ∃ u ∈ C, s ≤ u ∧ u < t :=
  d.resolve_right fun ⟨_,_,x,y⟩ => (x.trans_lt y).not_ge l.le

def Clear (C : Finset ℝ) (s t u v : ℝ) :=
  Apart C s u ∧ Apart C s v ∧ Apart C t u ∧ Apart C t v

lemma Clear.flip (h : Clear C s t u v) : Clear C u v s t :=
  ⟨h.1.flip,h.2.2.1.flip,h.2.1.flip,h.2.2.2.flip⟩

def tests (C : Finset ℝ) (H : ℝ → ℝ) (g : ℝ → Ray) :=
  C.image g ∪ (C ×ˢ C).image fun p => secant H p.1 p.2

lemma test_size (C : Finset ℝ) (H : ℝ → ℝ) (g : ℝ → Ray) :
    (tests C H g).card ≤ C.card + C.card^2 := by
  refine (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq ?_)
  rw [card_product,sq]

def Sep (T : Finset Ray) (s w t h : ℝ) :=
  ∃ a ∈ T, (read a s ≤ w ∧ h ≤ read a t) ∨ (w ≤ read a s ∧ read a t ≤ h)

lemma Sep.flip (h₀ : Sep R s w t h) : Sep R t h s w := by
  obtain ⟨a,i,r⟩ := h₀
  exact ⟨a,i,r.elim (fun x => .inr x.symm) (fun x => .inl x.symm)⟩

lemma left_end (m : Envelope R H) (d : ∀ t, Splits T x y t (g t))
    (e : Span R a s t) (f : Span R c u v)
    (k : i ∈ T) (l : j ∈ T) (ai : read a (x i) = y i) (cj : read c (x j) = y j)
    (ui : under R (x i) (y i)) (uj : under R (x j) (y j))
    (good : Clear C s t u v) (lt : s < u) :
    (∃ r, read a r = read c r ∧ under R r (read a r)) ∨
      Sep (tests C H g) (x i) (y i) (x j) (y j) := by
  rw [←ai] at ui
  rw [←cj] at uj
  rcases good.2.2.1.ne.lt_or_gt with b|b
  · obtain ⟨z,ez,tz,zu⟩ := good.2.2.1.cut b
    have xz := ((e.valid _).mp ui).2.trans_le tz
    have zy := zu.trans ((f.valid _).mp uj).1
    exact .inr ⟨g z,mem_union_left _ (mem_image_of_mem _ ez),
      .inl ⟨((d z i k).1 xz).le,((d z j l).2 zy).le⟩⟩
  rcases good.2.2.2.ne.lt_or_gt with z|z
  · exact .inl (crosses e f lt b z)
  obtain ⟨b₁,e₁,h₁,k₁⟩ := good.1.cut lt
  obtain ⟨b₂,e₂,h₂,k₂⟩ := good.2.2.2.flip.cut z
  have h := (k₁.trans f.lt).trans_le h₂
  exact .inr ⟨secant H b₁ b₂,mem_union_right _ (mem_image.mpr
    ⟨(b₁,b₂),mem_product.mpr ⟨e₁,e₂⟩,rfl⟩),.inr
    ⟨ai.ge.trans (cut_outer m h e h₁ k₂.le ui),
      (cut_inner m h f k₁.le h₂ uj).trans_eq cj⟩⟩

theorem cross_or_split (m : Envelope R H) (d : ∀ t, Splits T x y t (g t))
    (e : Span R a s t) (f : Span R c u v)
    (k : i ∈ T) (l : j ∈ T) (ai : read a (x i) = y i) (cj : read c (x j) = y j)
    (ui : under R (x i) (y i)) (uj : under R (x j) (y j)) (good : Clear C s t u v) :
    (∃ r, read a r = read c r ∧ under R r (read a r)) ∨
      Sep (tests C H g) (x i) (y i) (x j) (y j) := by
  rcases good.1.ne.lt_or_gt with h|h
  · exact left_end m d e f k l ai cj ui uj good h
  rcases left_end m d f e l k cj ai uj ui good.flip h with ⟨r,i,j⟩|h'
  · exact .inl ⟨r,i.symm,i ▸ j⟩
  exact .inr h'.flip

end
end OrchardRoots.Roof

#print axioms OrchardRoots.Roof.left_end
#print axioms OrchardRoots.Roof.cross_or_split

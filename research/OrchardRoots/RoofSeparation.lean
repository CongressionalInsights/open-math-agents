import RoofEnroll

/-!
# Testing all cross joins against an arbitrary family of upper bounds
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

def number (b : ℕ) := (2*b+1)+(2*b+1)^2

theorem one_sided (c : incident A f) (o : ∀ i ∈ T, under O (x i) (y i))
    (mp : 0 < m) (sz : A.card ≤ b*m) :
    ∃ (F : Finset Ray) (E : α → Finset α), F.card ≤ number b ∧
      (∀ p, E p ⊆ A ∧ (E p).card ≤ 16*m) ∧
      ∀ i ∈ T, ∀ j ∈ T, ¬ Sep F (x i) (y i) (x j) (y j) →
        ∀ p ∈ A, read (f p) (x i) = y i →
          ∀ q ∈ A, read (f q) (x j) = y j → q ∉ E p →
            ∃ r, read (f p) r = read (f q) r ∧ under O r (read (f p) r) := by
  let B := A.filter fun p => ∃ i ∈ T, read (f p) (x i) = y i
  have bs : B ⊆ A := filter_subset ..
  have cb : incident B f := fun t w =>
    (card_le_card (filter_subset_filter _ bs)).trans (c t w)
  obtain ⟨R,ore,r,bd,u⟩ := close_roof O B T f o
  obtain ⟨H,env⟩ := envelope_exists r
  have one (p) (e : p ∈ B) : ∃ a b, Span R (f p) a b := by
    obtain ⟨_,i,ei,l⟩ := mem_filter.mp e
    apply span_exists (w := x i) (bd p e)
    rw [l]
    exact u i ei
  choose! L N d using one
  have a : Narrow B L := narrow (fun p i => (d p i).start) cb env
  have z : Narrow B N := narrow (fun p i => (d p i).finish) cb env
  obtain ⟨C,E,s,e,clear⟩ := qualify a z mp ((card_le_card bs).trans sz)
  choose g star using split_exists T x y
  refine ⟨tests C H g,E,(test_size ..).trans (Nat.add_le_add s (Nat.pow_le_pow_left s 2)),
    fun p => ⟨(e p).1.trans bs,(e p).2⟩,?_⟩
  intro i hi j hj no p ep pe q eq qe blank
  have f₁ : p ∈ B := mem_filter.mpr ⟨ep,i,hi,pe⟩
  have f₂ : q ∈ B := mem_filter.mpr ⟨eq,j,hj,qe⟩
  obtain ⟨t,tie,low⟩ := (cross_or_split env star (d p f₁) (d q f₂) hi hj pe qe (u _ hi)
    (u _ hj) (clear p f₁ q f₂ blank)).resolve_right no
  exact ⟨t,tie,fun c e => low c (ore e)⟩

end
end OrchardRoots.Roof

#print axioms OrchardRoots.Roof.one_sided

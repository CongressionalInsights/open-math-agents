import ZoneWires

/-!
# Controlling lines by the extreme events on each wire
-/

namespace OrchardRoots.Depth
open Finset
open scoped Classical
noncomputable section

open Zone (Wires)
open Zone.Wires

variable {α β γ : Type} {A B : Finset α} {T U V : Finset β} {R : Finset γ}
  {f : Wires α} {g : Wires γ} {x y : β → α} {v h : β → ℝ}
  {p q : α} {i j : β} {a b c : γ} {k m n d D : ℕ} {w s t z : ℝ}
  {P : ℝ → ℝ → Prop}

def Top (g : Wires γ) (R : Finset γ) (a : γ) (s : ℝ) :=
  a ∈ R ∧ ∀ b ∈ R, g.value b s ≤ g.value a s

def Up (P : ℝ → ℝ → Prop) := (∀ {r s t : ℝ}, P r s → s ≤ t → P r t) ∧
    (∀ {r s t u : ℝ}, P r s → s - r ≤ u - t → P t u)

lemma superior (u : Top g R b s) (l : a ∈ R) (r : c ∈ R)
    (ab : g.speed a ≤ g.speed b) (bc : g.speed b ≤ g.speed c) (t : ℝ) :
    g.value a t ≤ g.value b t ∨ g.value c t ≤ g.value b t := by
  rcases le_total s t with st|ts
  · left
    have w := u.2 a l
    unfold value at *
    nlinarith only [w,mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr ab)]
  right
  have w := u.2 c r
  unfold value at *
  nlinarith only [w,mul_nonneg (sub_nonneg.mpr ts) (sub_nonneg.mpr bc)]

lemma peak (g : Wires γ) (r : R.Nonempty) (s : ℝ) : ∃ a, Top g R a s :=
  exists_max_image R (fun a => g.value a s) r

def reaches (g : Wires γ) (R : Finset γ) (P : ℝ → ℝ → Prop)
    (v h : β → ℝ) (i : β) := ∃ a ∈ R, P (h i) (g.value a (v i))

def hosts (f : Wires α) (T : Finset β) (v h : β → ℝ) (p : α) :=
  T.filter fun i => f.value p (v i) = h i

lemma shield (f : Wires α) (T : Finset β) (g : Wires γ)
    (v h : β → ℝ) (up : Up P) (r : R.Nonempty) (p : α) :
    ∃ a b, (∃ t, Top g R a t) ∧ (∃ t, Top g R b t) ∧
      ∀ i ∈ hosts f T v h p, reaches g R P v h i →
        P (h i) (g.value a (v i)) ∨ P (h i) (g.value b (v i)) := by
  choose M tM using peak g r
  let W := (hosts f T v h p).filter (reaches g R P v h)
  have hi (i) (e : i ∈ W) : P (h i) (g.value (M (v i)) (v i)) := by
    obtain ⟨_,a,ea,u⟩ := mem_filter.mp e
    exact up.1 u ((tM (v i)).2 a ea)
  have onF (i) (e : i ∈ W) : f.value p (v i) = h i :=
    (mem_filter.mp (mem_filter.mp e).1).2
  let L := W.filter fun i => g.speed (M (v i)) ≤ f.speed p
  let H := W.filter fun i => f.speed p ≤ g.speed (M (v i))
  have left : ∃ a, (∃ t, Top g R a t) ∧ ∀ i ∈ L, P (h i) (g.value a (v i)) := by
    rcases L.eq_empty_or_nonempty with e|e
    · exact ⟨M 0,⟨0,tM 0⟩,by simp [e]⟩
    obtain ⟨j,ej,last⟩ := exists_max_image L v e
    obtain ⟨jW,js⟩ := mem_filter.mp ej
    refine ⟨_,⟨v j,tM (v j)⟩,?_⟩
    intro i ei
    have iW := (mem_filter.mp ei).1
    have z := hi j jW
    rw [← onF j jW] at z
    rw [← onF i iW]
    apply up.2 z
    unfold value
    nlinarith only [mul_nonneg (sub_nonneg.mpr (last i ei)) (sub_nonneg.mpr js)]
  have right : ∃ b, (∃ t, Top g R b t) ∧ ∀ i ∈ H, P (h i) (g.value b (v i)) := by
    rcases H.eq_empty_or_nonempty with e|e
    · exact ⟨M 0,⟨0,tM 0⟩,by simp [e]⟩
    obtain ⟨j,ej,first⟩ := exists_min_image H v e
    obtain ⟨jW,js⟩ := mem_filter.mp ej
    refine ⟨_,⟨v j,tM (v j)⟩,?_⟩
    intro i ei
    have iW := (mem_filter.mp ei).1
    have z := hi j jW
    rw [← onF j jW] at z
    rw [← onF i iW]
    apply up.2 z
    unfold value
    nlinarith only [mul_nonneg (sub_nonneg.mpr (first i ei)) (sub_nonneg.mpr js)]
  obtain ⟨a,atop,la⟩ := left
  obtain ⟨b,btop,hb⟩ := right
  refine ⟨a,b,atop,btop,?_⟩
  intro i ei k
  have ew : i ∈ W := mem_filter.mpr ⟨ei,k⟩
  rcases le_total (g.speed (M (v i))) (f.speed p) with u|u
  · exact Or.inl (la _ (mem_filter.mpr ⟨ew,u⟩))
  exact Or.inr (hb _ (mem_filter.mpr ⟨ew,u⟩))

end
end OrchardRoots.Depth

#print axioms OrchardRoots.Depth.superior
#print axioms OrchardRoots.Depth.shield

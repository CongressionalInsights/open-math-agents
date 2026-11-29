import ListCapture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ByContra
/-! The R7 oblique-core counting argument over a linearly ordered field.
The point-line incidence assumptions are fields of Geometry. The two open
geometric premises are explicit predicates. -/
open scoped Classical BigOperators
namespace Erdos101ObliqueCapture
/-- The only geometric interfaces used by the counting proof. -/
structure Geometry (𝕜 : Type) where
  Point : Type
  Line : Type
  join : Point × Point → Line
  coord : Point → Fin 2 → 𝕜
  on : Point → Line → Prop
  four : Finset Point → Line → Prop
  cap : Finset Point → Prop
  cap_mono : ∀ {W U}, W ⊆ U → cap U → cap W
  through_unique : ∀ {W L p u}, four W L → on p L → on u L → p ≠ u → join (p,u) = L
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

def ObliqueSparse (g : Geometry 𝕜) : Prop :=
  ∀ δ : 𝕜, 0 < δ → ∃ N : ℕ,
    ∀ U W : Finset g.Point, N ≤ U.card → W ⊆ U → g.cap U →
      δ * (U.card : 𝕜) ≤ W.card →
      ∀ lam : 𝕜, lam ≠ 0 → lam ≠ -1 →
        (∃ A : Finset 𝕜, δ * (U.card : 𝕜) ≤ A.card ∧
          ∀ a ∈ A, 3 ≤ (U.filter (fun p => g.coord p 0 = a)).card) →
        (∃ B : Finset 𝕜, δ * (U.card : 𝕜) ≤ B.card ∧
          ∀ b ∈ B, 3 ≤ (U.filter (fun p => g.coord p 1 = b)).card) →
        (∃ S : Finset 𝕜, δ * (U.card : 𝕜) ≤ S.card ∧
          ∀ s ∈ S, 3 ≤ (U.filter (fun p => g.coord p 0 + g.coord p 1 = s)).card) →
        (∃ D : Finset 𝕜, δ * (U.card : 𝕜) ≤ D.card ∧
          ∀ d ∈ D, 3 ≤ (U.filter (fun p => g.coord p 1 = lam * g.coord p 0 + d)).card) →
        (∀ p ∈ W, ∃ A : Finset (g.Line), δ * (W.card : 𝕜) ≤ A.card ∧
          ∀ L ∈ A, g.on p L ∧ g.four W L) →
        ∀ Lob : Finset (g.Line),
          (∀ L ∈ Lob, g.four W L ∧
            ∀ p ∈ W, ∀ q ∈ W, g.on p L → g.on q L → p ≠ q →
              g.coord p 0 ≠ g.coord q 0 ∧ g.coord p 1 ≠ g.coord q 1 ∧ g.coord p 0 + g.coord p 1 ≠ g.coord q 0 + g.coord q 1 ∧
              g.coord p 1 - lam * g.coord p 0 ≠ g.coord q 1 - lam * g.coord q 0) →
          (Lob.card : 𝕜) < δ * (W.card : 𝕜) ^ 2

def FixedShapeSparse (g : Geometry 𝕜) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ W : Finset g.Point, W.card ≤ n → g.cap W →
    ∀ (r : 𝕜) (F : Finset (g.Line)),
      (∀ L ∈ F, g.four W L ∧
        ∃ q : Fin 4 → g.Point, (∀ i, q i ∈ W ∧ g.on (q i) L) ∧
          Function.Injective (fun i => g.coord (q i) 0) ∧
          (g.coord (q 3) 0-g.coord (q 2) 0)*(g.coord (q 1) 0-g.coord (q 0) 0) = r*((g.coord (q 3) 0-g.coord (q 0) 0)*(g.coord (q 1) 0-g.coord (q 2) 0))) →
      k^2 * F.card ≤ n^2

def LocalLists (g : Geometry 𝕜) : Prop :=
  ∀ δ : 𝕜, 0 < δ → ∃ K N : ℕ, ∀ U W : Finset g.Point,
    N ≤ U.card → W ⊆ U → g.cap U →
    δ * (U.card : 𝕜) ≤ W.card → ∀ lam : 𝕜, lam ≠ 0 → lam ≠ -1 →
    (∀ f : g.Point → 𝕜, (f = (fun p => g.coord p 0) ∨ f = (fun p => g.coord p 1) ∨
      f = (fun p => g.coord p 0 + g.coord p 1) ∨ f = (fun p => g.coord p 1 - lam*g.coord p 0)) →
      ∃ B : Finset 𝕜, δ * (U.card : 𝕜) ≤ B.card ∧
        ∀ b ∈ B, 3 ≤ (U.filter (fun p => f p = b)).card) →
    (∀ p ∈ W, ∃ A : Finset (g.Line), δ * (W.card : 𝕜) ≤ A.card ∧
      ∀ L ∈ A, g.on p L ∧ g.four W L) →
    ∀ Lob : Finset (g.Line), δ * (W.card : 𝕜)^2 ≤ Lob.card →
    (∀ L ∈ Lob, g.four W L ∧
      ∀ p ∈ W, ∀ q ∈ W, g.on p L → g.on q L → p ≠ q →
        g.coord p 0 ≠ g.coord q 0 ∧ g.coord p 1 ≠ g.coord q 1 ∧ g.coord p 0+g.coord p 1 ≠ g.coord q 0+g.coord q 1 ∧ g.coord p 1-lam*g.coord p 0 ≠ g.coord q 1-lam*g.coord q 0) →
    ∃ (R : Finset 𝕜) (P : 𝕜 → Finset g.Point) (F : 𝕜 → Finset (g.Line)),
      (∑ r ∈ R, (P r).card) ≤ K * U.card ∧
      U.card^2 ≤ K * ∑ r ∈ R, (F r).card ∧
      ∀ r ∈ R, P r ⊆ W ∧ F r ⊆ Lob ∧ ∀ L ∈ F r,
        (∃ p ∈ P r, ∃ u ∈ P r, p ≠ u ∧ g.on p L ∧ g.on u L) ∧
        ∃ q : Fin 4 → g.Point, (∀ i, q i ∈ W ∧ g.on (q i) L) ∧
          Function.Injective (fun i => g.coord (q i) 0) ∧
          (g.coord (q 3) 0-g.coord (q 2) 0)*(g.coord (q 1) 0-g.coord (q 0) 0) = r*((g.coord (q 3) 0-g.coord (q 0) 0)*(g.coord (q 1) 0-g.coord (q 2) 0))

theorem obliqueSparse_of_localLists (g : Geometry 𝕜) : FixedShapeSparse g → LocalLists g → ObliqueSparse g := by
  classical
  intro fixed capture δ hδ
  obtain ⟨K,N,hcap⟩ := capture δ hδ
  let k := K*K+1
  obtain ⟨M,hfixed⟩ := fixed k (by dsimp [k]; omega)
  refine ⟨max 1 (max M N), ?_⟩
  intro U W hN hWU hnc hsize lam hl0 hl1 hx hy hs hd hcore Lob hL
  by_contra! dense
  have frame : ∀ f : g.Point → 𝕜, (f = (fun p => g.coord p 0) ∨ f = (fun p => g.coord p 1) ∨
      f = (fun p => g.coord p 0+g.coord p 1) ∨ f = (fun p => g.coord p 1-lam*g.coord p 0)) →
      ∃ B : Finset 𝕜, δ*(U.card : 𝕜) ≤ B.card ∧
        ∀ b ∈ B, 3 ≤ (U.filter (fun p => f p = b)).card := by
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hs
    · obtain ⟨B,hB,counts⟩ := hd
      refine ⟨B,hB,?_⟩
      intro b hb
      have heq : U.filter (fun p => g.coord p 1-lam*g.coord p 0 = b) =
          U.filter (fun p => g.coord p 1 = lam*g.coord p 0+b) := by
        apply Finset.filter_congr
        intro p _
        constructor <;> intro he <;> linarith only [he]
      change 3 ≤ (U.filter (fun p => g.coord p 1-lam*g.coord p 0 = b)).card
      rw [heq]
      exact counts b hb
  obtain ⟨R,P,F,hbudget,hmass,hclasses⟩ :=
    hcap U W (by omega) hWU hnc hsize lam hl0 hl1 frame hcore Lob dense hL
  have capW := g.cap_mono hWU hnc
  have witnesses (r : 𝕜) (hr : r ∈ R) (L : g.Line) (h : L ∈ F r) :
      ∃ p ∈ P r, ∃ u ∈ P r, g.join (p,u) = L := by
    obtain ⟨_,hsub,hdata⟩ := hclasses r hr
    obtain ⟨p,hp,u,hu,hne,hpL,huL⟩ := (hdata L h).1
    exact ⟨p,hp,u,hu,
      g.through_unique ((hL L (hsub h)).1) hpL huL hne⟩
  obtain ⟨r,hr,hmany⟩ := Erdos101ListCapture.large_class (fun z : g.Point × g.Point => g.join z)
    R P F K U.card (by omega) hbudget hmass witnesses
  obtain ⟨_,hsub,hdata⟩ := hclasses r hr
  have hf := hfixed U.card (by omega) W (Finset.card_le_card hWU) capW r (F r)
    (fun L h => ⟨(hL L (hsub h)).1,(hdata L h).2⟩)
  exact (Nat.not_lt_of_ge hf) hmany

end Erdos101ObliqueCapture

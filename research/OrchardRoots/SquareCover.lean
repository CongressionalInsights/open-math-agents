import FaceMotion
import ScalarEscape

/-!
# Only boundedly many exceptions for four fixed pivots

Keep the curves fixed on the four other labels. The uniform bound
depends only on their degrees. It counts distinct first coordinates.
-/

namespace OrchardRoots.Web
open Filter Motion
open scoped Classical
noncomputable section

variable {p q r d b h w z : Tests → Mark ℝ}

lemma across_face (o : ∀ i, Face (p i) (q i) (r i) (d i) (b i) (h i) (w i) (z i)) :
    Face (takeMark p) (takeMark q) (takeMark r) (takeMark d) (takeMark b) (takeMark h)
      (takeMark w) (takeMark z) :=
  ⟨across_join fun i => (o i).base,across_join fun i => (o i).west,
    across_join fun i => (o i).east,across_join fun i => (o i).far⟩

lemma across_bad (bad : ∀ i, ¬ balanced (p i) (q i) (r i) (d i) (b i) (h i) (w i) (z i)) :
    ¬ balanced (takeMark p) (takeMark q) (takeMark r) (takeMark d) (takeMark b) (takeMark h)
      (takeMark w) (takeMark z) :=
  across_ne (x := fun i => pitch (p i) (q i) (r i) * pitch (w i) (d i) (p i) *
      pitch (z i) (h i) (w i) * pitch (r i) (b i) (z i))
    (y := fun i => pitch (r i) (q i) (p i) * pitch (z i) (b i) (r i) *
      pitch (p i) (d i) (w i) * pitch (w i) (h i) (z i)) bad

structure Rim where
  p : Mark ℝ
  r : Mark ℝ
  w : Mark ℝ
  z : Mark ℝ

def failures (P R W Z : Curve) (q d b h : Mark ℝ) : Set Rim :=
  {a | Face a.p q a.r d b h a.w a.z ∧
    meets P a.p ∧ meets R a.r ∧ meets W a.w ∧ meets Z a.z ∧ ¬ balanced a.p q a.r d b h a.w a.z}

theorem few_failures (k : ℕ) : ∃ m : ℕ, ∀ P R W Z : Curve,
    P.totalDegree ≤ k → R.totalDegree ≤ k → W.totalDegree ≤ k → Z.totalDegree ≤ k →
    ∀ q d b h : Mark ℝ, ∃ S : Finset ℝ, S.card ≤ m ∧
      ∀ a ∈ failures P R W Z q d b h, a.p.1.1 ∈ S := by
  by_contra! e
  choose P R W Z hp hr hw hz q d b h hit using e
  let T (m) := failures (P m) (R m) (W m) (Z m) (q m) (d m) (b m) (h m)
  obtain ⟨a,ha,H,n⟩ := scalar_escape (fun a : Rim => a.p.1.1) T hit
  let p (s) := (a s).p
  let r (s) := (a s).r
  let w (s) := (a s).w
  let z (s) := (a s).z
  have o := across_face (p := p) (r := r) (w := w) (z := z)
    (q := q ∘ cost) (d := d ∘ cost) (b := b ∘ cost) (h := h ∘ cost) (fun s => (ha s).1)
  have bad := across_bad (p := p) (r := r) (w := w) (z := z)
    (q := q ∘ cost) (d := d ∘ cost) (b := b ∘ cost) (h := h ∘ cost)
    (fun s => (ha s).2.2.2.2.2)
  exact bad (o.motion (guide P hp fun s => (ha s).2.1)
    (guide R hr fun s => (ha s).2.2.1) (guide W hw fun s => (ha s).2.2.2.1)
    (guide Z hz fun s => (ha s).2.2.2.2.1) H n (quiet_const q H).1
    (quiet_const d H).1 (quiet_const b H).1 (quiet_const h H).1)

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.few_failures

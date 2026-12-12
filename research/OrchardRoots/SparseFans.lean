import GroundFans
import SparseWords

/-!
# Seven simultaneous sparse transfers at one common point are rare
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

variable {f : Fin 7 → Line → Line}

def Thin (S : Finset ℝ²) (D : Finset Line) (B : ℕ) (f : Fin 7 → Line → Line)
    (x : Line → ℝ²) : Prop :=
  ∀ i, (D.image fun a => (x (f 0 a),x (f i a))).card ≤ B*S.card

lemma Thin.restrict (s : Thin S D B f x) (u : U ⊆ D) : Thin S U B f x :=
  fun i => (card_le_card (image_mono _ u)).trans (s i)

lemma thinning (C B : ℕ) (cp : 0 < C) (bp : 0 < B) :
    ∃ K : ℕ, 0 < K ∧ ∀ {S : Finset ℝ²} {T D : Finset Line} {y x : Line → ℝ²}
      {f : Fin 7 → Line → Line}, 0 < S.card → (∀ l ∈ T, l ∈ four S) →
    Marked S T y → Marked S T x → (∀ l ∈ T, x l ≠ y l) → Bundle T D y f →
    Thin S D B f x → S.card^2 ≤ C*D.card →
      ∃ U ⊆ D, S.card^2 ≤ K*U.card ∧ Locked U x f := by
  obtain ⟨K,kp,t⟩ := lock_word univ (0 : Fin 7) C B cp bp
  refine ⟨K,kp,?_⟩
  intro S T D y x f n sub py px ne b small mass
  have mem (a) (h : a ∈ D) : y a ∈ S := (b.same a h 0) ▸ (py _ (b.inside 0 a h)).1
  have inj (i) (a) (ha : a ∈ D) (d) (hd : d ∈ D)
      (e : x (f i a) = x (f i d)) (p : y a = y d) : a = d := by
    have one := b.inside i a ha
    have two := b.inside i d hd
    have u := (b.same a ha i).trans (p.trans (b.same d hd i).symm)
    apply b.exactID i ha hd
    rw [←line_through (sub _ one) (px _ one).2 (py _ one).2 (ne _ one),e,u]
    exact line_through (sub _ two) (px _ two).2 (py _ two).2 (ne _ two)
  obtain ⟨U,u,size,same⟩ := t (a := fun i a => x (f i a)) n mem inj small mass
  exact ⟨U,u,size,fun i => same i (mem_univ _)⟩

theorem few_bundles (C B : ℕ) (cp : 0 < C) (bp : 0 < B) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T D : Finset Line} {y x z : Line → ℝ²}
      {f : Fin 7 → Line → Line}, N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    Trio S T y x z → Bundle T D y f → Thin S D B f x → Thin S D B f z →
    C*D.card < S.card^2 := by
  obtain ⟨K,kp,l⟩ := thinning C B cp bp
  obtain ⟨R,rp,r⟩ := thinning K B kp bp
  obtain ⟨N,small⟩ := Local.no_completion (Fin 7) 4 R 1 0 1 2
    (by decide) (by decide) (by decide) (by decide) rp (by decide) (by simp)
  refine ⟨N+1,?_⟩
  intro S T D y x z f hn cap o b left right
  have pos : 0 < S.card := by omega
  by_contra! mass
  obtain ⟨V,vd,m,h⟩ := l pos o.sub o.pivot o.first o.xy b left mass
  obtain ⟨U,uv,high,g⟩ := r pos o.sub o.pivot o.last o.zy
    (b.restrict vd) (right.restrict vd) m
  obtain ⟨s,table,fourth⟩ := bundle_table o (b.restrict (uv.trans vd))
    (fun i a ha d hd => h i a (uv ha) d (uv hd)) g
  exact (small (by omega) cap (by rw [one_mul];exact card_image_le)
    (cap_chart cap Subset.rfl) table fourth).not_ge high

end
end OrchardRoots.History

#print axioms OrchardRoots.History.few_bundles

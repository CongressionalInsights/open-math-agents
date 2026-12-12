import TwoRatios
import Spatial

/-!
# From two complementary ratios to one weight per endpoint

The labels used below are the actual endpoint coordinates at one fixed
slot. Their ordered pairs still distinguish the original edge IDs.
-/

namespace OrchardRoots.Motion
open Finset Spatial
open scoped Classical
noncomputable section

variable {ι I : Type} {A : Finset P} {S : Finset I} {X Z : I → ι → P}
  {Y : I → P} {W : I → ι → ℝ} {n K k : ℕ}

def coord : Fin 3 → P → ℝ := ![fun _ => 1, Prod.fst, Prod.snd]

lemma coord_mixes (i : Fin 3) : mixes (coord i) := by
  rintro a b _ t rfl
  fin_cases i
  · change (1:ℝ) = t*1 + (1-t)*1
    ring
  · rfl
  · rfl

lemma coord_nonzero (a b : P) (t : ℝ) :
    ∃ i, a = b ∨ t * coord i a - coord i b ≠ 0 := by
  by_cases ne : a = b
  · exact ⟨0,Or.inl ne⟩
  by_cases e : t = 1
  · subst t
    by_cases h : a.1 = b.1
    · refine ⟨2,Or.inr fun eq => ne (Prod.ext h ?_)⟩
      change 1*a.2-b.2 = 0 at eq
      linarith
    refine ⟨1,Or.inr fun eq => h ?_⟩
    change 1*a.1-b.1 = 0 at eq
    linarith
  refine ⟨0,Or.inr fun eq => e ?_⟩
  change t*1-1 = 0 at eq
  linarith

lemma label_function (S : Finset I) (x : I → ι → P) (j : ι)
    (same : ∀ a ∈ S, ∀ b ∈ S, ∀ i, x a i = x b i → x a = x b)
    (val : (ι → P) → ℝ) (nz : ∀ a ∈ S, val (x a) ≠ 0) :
    ∃ u : P → ℝ, (∀ p, u p ≠ 0) ∧ ∀ a ∈ S, u (x a j) = val (x a) := by
  have h (p : P) : ∃ t : ℝ, t ≠ 0 ∧ ∀ a ∈ S, x a j = p → t = val (x a) := by
    by_cases e : ∃ b ∈ S, x b j = p
    · obtain ⟨b,hb,rfl⟩ := e
      exact ⟨_,nz b hb,fun a ha eq => congrArg val (same b hb a ha j eq.symm)⟩
    exact ⟨1,one_ne_zero,fun a ha eq => (e ⟨a,ha,eq⟩).elim⟩
  choose u nu he using h
  exact ⟨u,nu,fun a ha => he _ a ha rfl⟩

lemma scalar_weights {a b s : ℝ} (an : a ≠ 0) (bn : b ≠ 0) (w : P)
    (e : s*a = (1-s)*b) :
    a⁻¹ • ((1-s) • w) = (-b⁻¹) • ((-s) • w) := by
  rw [← mul_smul,← mul_smul]
  congr 1
  field_simp
  linear_combination -e

lemma weighted_pairs (o : Table A S X Z Y W) (i j : ι) (ij : i ≠ j)
    (a b : (ι → P) → ℝ) (an : ∀ r ∈ S, a (X r) ≠ 0)
    (eq : ∀ r ∈ S, W r j * a (X r) = (1-W r j) * b (Z r)) :
    ∃ u v : P → ℝ, (∀ p, u p ≠ 0) ∧ (∀ p, v p ≠ 0) ∧
      S.card ≤ (agreements A u v).card := by
  have bn (r) (hr : r ∈ S) : b (Z r) ≠ 0 := by
    intro h
    have e := eq r hr
    rw [h,mul_zero] at e
    exact mul_ne_zero ((o.cell r hr).nz j) (an r hr) e
  obtain ⟨u,nu,hu⟩ := label_function S X j o.sameX (fun x => (a x)⁻¹)
    (fun r hr => inv_ne_zero (an r hr))
  obtain ⟨v,nv,hv⟩ := label_function S Z j o.sameZ (fun z => -(b z)⁻¹)
    (fun r hr => neg_ne_zero.mpr (inv_ne_zero (bn r hr)))
  refine ⟨u,v,nu,nv,card_le_card_of_injOn (fun r => (X r j,Z r j)) ?_ ?_⟩
  · intro r hr
    have c := o.cell r hr
    refine mem_filter.mpr ⟨mem_product.mpr ⟨o.mx r hr j,o.mz r hr j⟩,
      c.separated ij.symm,Y r,o.my r hr,?_⟩
    change u (X r j) • (X r j - Y r) = v (Z r j) • (Z r j - Y r)
    rw [hu r hr,hv r hr,(c.on j).1,(c.on j).2]
    exact scalar_weights (an r hr) (bn r hr) _ (eq r hr)
  intro r hr q hq e
  exact o.pair r hr q hq (o.sameX r hr q hq j (congrArg Prod.fst e))
    (o.sameZ r hr q hq j (congrArg Prod.snd e))

theorem separate (o : Table A S X Z Y W) (hn : 0 < n) (d : n^2 ≤ K*S.card)
    (i j : ι) (ij : i ≠ j) (f g : (ι → P) → ℝ)
    (e : ∀ r ∈ S, W r i = f (X r) * W r j)
    (h : ∀ r ∈ S, 1-W r i = g (Z r) * (1-W r j)) :
    ∃ u v : P → ℝ, (∀ p, u p ≠ 0) ∧ (∀ p, v p ≠ 0) ∧
      n^2 ≤ K * 3 * (agreements A u v).card := by
  choose l hl using fun r => coord_nonzero (X r i) (X r j) (f (X r))
  obtain ⟨m,T,ts,mass,good⟩ := color l hn d
  rw [Fintype.card_fin] at mass
  let a := fun x => f x * coord m (x i) - coord m (x j)
  let b := fun z => coord m (z j) - g z * coord m (z i)
  have nz (r) (hr : r ∈ T) : a (X r) ≠ 0 := by
    unfold a
    rw [← good r hr]
    exact (hl r).resolve_left ((o.cell r (ts hr)).distinct.ne ij)
  have eq (r) (hr : r ∈ T) : W r j * a (X r) = (1-W r j) * b (Z r) := by
    have e' := (o.cell r (ts hr)).equation (e r (ts hr)) (coord_mixes m)
    rw [h r (ts hr)] at e'
    unfold a b
    linear_combination e'
  obtain ⟨u,v,nu,nv,bound⟩ := weighted_pairs (o.sub ts) i j ij a b nz eq
  exact ⟨u,v,nu,nv,mass.trans (Nat.mul_le_mul_left _ bound)⟩

end
end OrchardRoots.Motion

import FormalConjectures.GreensOpenProblems.«69»

-- Credit: @CongressionalInsights

/-! A reduction of Ben Green's linear cubic extraction conjecture. Thin a
bounded-size line neighborhood while retaining the ordered endpoints and
exactly one third mark. The surviving pairs live in the same sampled set. -/
namespace OMA.R_Green69_green_69_R1
open Finset Green69
open scoped Classical

/-- Simultaneously realize many prescribed intersection patterns of size three.
Each index may have its own bounded support and designated triple. -/
def H1 : Prop :=
  ∀ (V I : Type) [DecidableEq V] (A : Finset V) (E : Finset I)
    (block want : I → Finset V) (k : ℕ),
    (∀ e ∈ E, want e ⊆ block e ∧ block e ⊆ A ∧ (want e).card = 3 ∧ (block e).card ≤ k) →
    ∃ R ⊆ A, E.card ≤ 2^k * (E.filter fun e => R ∩ block e = want e).card

/-- Linear-size cubic extraction using only ordered pairs on exactly
three-point lines, with the original arbitrary fixed line cap. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ R : Finset (ℝ × ℝ),
    AtMostOnLine k R →
    δ * (R.card : ℝ)^2 ≤
      ((R ×ˢ R).filter fun e => e.1 ≠ e.2 ∧
        (R.filter fun p => p ∈ line[ℝ,e.1,e.2]).card = 3).card →
    ∃ S ⊆ R, c * R.card ≤ S.card ∧ OnCubic S

theorem at_cap (sample : H1) (k : ℕ) (extract : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ R : Finset (ℝ × ℝ),
    AtMostOnLine k R →
    δ * (R.card : ℝ)^2 ≤
      ((R ×ˢ R).filter fun e => e.1 ≠ e.2 ∧
        (R.filter fun p => p ∈ line[ℝ,e.1,e.2]).card = 3).card →
    ∃ S ⊆ R, c * R.card ≤ S.card ∧ OnCubic S) :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
      δ * (A.card : ℝ)^2 ≤ numPairsWithThird A → ∃ S ⊆ A, c*A.card ≤ S.card ∧ OnCubic S := by
  classical
  intro δ hd
  let ρ := δ / (2:ℝ)^k
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨c,hc,green⟩ := extract ρ hr
  refine ⟨c*Real.sqrt ρ,mul_pos hc (Real.sqrt_pos.2 hr),?_⟩
  intro A cap dense
  let E := (A ×ˢ A).filter fun e => e.1 ≠ e.2 ∧ ∃ z ∈ A, z ≠ e.1 ∧ z ≠ e.2 ∧
    z ∈ line[ℝ,e.1,e.2]
  let block (e : (ℝ × ℝ) × (ℝ × ℝ)) := A.filter fun p => p ∈ line[ℝ,e.1,e.2]
  have witnesses (e) (he : e ∈ E) :
      ∃ T : Finset (ℝ × ℝ), T ⊆ block e ∧ T.card = 3 ∧ e.1 ∈ T ∧ e.2 ∈ T := by
    obtain ⟨hA,hn,z,hz,h₁,h₂,hline⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hA
    refine ⟨{e.1,e.2,z},?_,by simp [hn,Ne.symm h₁,Ne.symm h₂],by simp,by simp⟩
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨ha,left_mem_affineSpan_pair ..⟩
    · exact mem_filter.mpr ⟨hb,right_mem_affineSpan_pair ..⟩
    · exact mem_filter.mpr ⟨hz,hline⟩
  let want (e) := if he : e ∈ E then (witnesses e he).choose else ∅
  have spec (e) (he : e ∈ E) : want e ⊆ block e ∧ (want e).card = 3 ∧
      e.1 ∈ want e ∧ e.2 ∈ want e := by simpa [want,he] using (witnesses e he).choose_spec
  have lineCap (e) : (block e).card ≤ k := by
    apply cap _ (filter_subset ..)
    have h : Collinear ℝ (line[ℝ,e.1,e.2] : Set (ℝ × ℝ)) := by
      unfold Collinear
      rw [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
      exact collinear_pair ℝ e.1 e.2
    apply h.subset
    exact fun p hp => (mem_filter.mp hp).2
  obtain ⟨R,sub,hR⟩ := sample _ _ A E block want k fun e he =>
    ⟨(spec e he).1,filter_subset ..,(spec e he).2.1,lineCap e⟩
  let T := (R ×ˢ R).filter fun e => e.1 ≠ e.2 ∧ (R.filter fun p => p ∈ line[ℝ,e.1,e.2]).card = 3
  have bound : (E.filter fun e => R ∩ block e = want e) ⊆ T := by
    intro e he
    obtain ⟨he,eq⟩ := mem_filter.mp he
    obtain ⟨_,sz,ha,hb⟩ := spec e he
    rw [← eq] at ha hb sz
    have same : R.filter (fun p => p ∈ line[ℝ,e.1,e.2]) = R ∩ block e := by
      ext p
      simp only [block,mem_filter,mem_inter]
      exact ⟨fun ⟨h,l⟩ => ⟨h,sub h,l⟩, fun ⟨h,_,l⟩ => ⟨h,l⟩⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp ha).1,(mem_inter.mp hb).1⟩,
      (mem_filter.mp he).2.1,same ▸ sz⟩
  change δ * (A.card : ℝ)^2 ≤ (E.card : ℝ) at dense
  have hE := hR.trans (Nat.mul_le_mul_left _ (card_le_card bound))
  have realE : (E.card : ℝ) ≤ (2:ℝ)^k * T.card := by exact_mod_cast hE
  have many : ρ * (A.card : ℝ)^2 ≤ T.card := by
    dsimp [ρ]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    simpa [mul_comm] using dense.trans realE
  have smaller : (R.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card sub
  have hT : T.card ≤ R.card^2 := by
    simpa [T,pow_two] using card_filter_le (R ×ˢ R)
      (fun e => e.1 ≠ e.2 ∧ (R.filter fun p => p ∈ line[ℝ,e.1,e.2]).card = 3)
  have hs : Real.sqrt ρ * A.card ≤ R.card := by
    have hh : ρ * (A.card : ℝ)^2 ≤ (R.card : ℝ)^2 := many.trans (by exact_mod_cast hT)
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt hr.le]
  obtain ⟨S,hSR,hsize,hpoly⟩ := green R (fun B hB => cap B (hB.trans sub))
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) smaller 2) hr.le).trans many)
  exact ⟨S,hSR.trans sub,by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hs hc.le).trans hsize,hpoly⟩

theorem main : H1 → H2 → type_of% @Green69.green_69 := by
  intro sample extract k
  exact at_cap sample k (extract k)

end OMA.R_Green69_green_69_R1

import WeakJoins
import Family
import Tripartite

/-!
# Reidemeister energy forces a curve of bounded degree

A partial Latin table of actual collinear triples is enough. No lower
bound on the extra moments in the R5 hypotheses is needed here.
-/
namespace OrchardRoots.Energy
open Finset Green69 LatinTable
open scoped Classical

theorem high_energy_curve
    (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset Pt) (L : Table),
      N ≤ A.card → Planar A k L → δ * (A.card : ℝ)^5 ≤ L.energy →
      Motion.Capture A A.card d c := by
  have hp : 0 < k := by omega
  let m := k+3
  obtain ⟨d,c,hc,M,finish⟩ := Motion.aligned_curve k hp (scale δ k m) (scale_pos hδ hp m)
  obtain ⟨N,hN⟩ := exists_nat_gt ((m : ℝ)*k / (δ/4))
  refine ⟨d,c,hc,max (max N M) 1,?_⟩
  intro A L hn planar energy
  have hnm := (le_max_left ..).trans hn
  have hn' : 0 < A.card := (le_max_right ..).trans hn
  have large : (m : ℝ) * k ≤ δ/4 * A.card := by
    rw [mul_comm (δ/4),← div_le_iff₀ (by positivity : 0 < δ/4)]
    exact hN.le.trans (Nat.cast_le.mpr ((le_max_left ..).trans hnm))
  obtain ⟨R,F,hF,hr,pack⟩ := many_joins planar hδ hp m hn' large energy
  have hscale := scale_pos hδ hp m
  have hpos : 0 < (R.card : ℝ) := lt_of_lt_of_le (by positivity) hr
  obtain ⟨T,p,marks,D,dt,hd,G,hg,moves,sep⟩ :=
    pack.to_lines planar (card_pos.mp (by exact_mod_cast hpos))
  rw [← hd] at hr
  exact finish A T p ((le_max_right ..).trans hnm) planar.cap marks D dt hr 1 G
    (hg.trans hF).symm.le moves sep


/-- A weakening of the conclusion in the low energy branch. -/
def LowCapture (k : ℕ) :=
  ∀ γ : ℝ, 0 < γ → ∃ η : ℝ, 0 < η ∧ ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧
    ∃ N : ℕ, ∀ (A : Finset Pt) (L : Table), N ≤ A.card → Planar A k L →
      γ * (A.card : ℝ)^2 ≤ L.T.card → (L.energy : ℝ) < η * (A.card : ℝ)^5 →
      Motion.Capture A A.card d c

lemma smaller {A : Finset Pt} {d d' : ℕ} {c c' : ℝ} (dd : d ≤ d') (cc : c' ≤ c)
    (h : Motion.Capture A A.card d c) : Motion.Capture A A.card d' c' := by
  obtain ⟨F,nf,sf,big⟩ := h
  exact ⟨F,nf,sf.trans dd,(mul_le_mul_of_nonneg_right cc (Nat.cast_nonneg _)).trans big⟩

theorem dense_tables {k : ℕ} (hk : 3 ≤ k) (h : LowCapture k) (γ : ℝ) (hg : 0 < γ) :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset Pt) (L : Table),
      N ≤ A.card → Planar A k L → γ*(A.card : ℝ)^2 ≤ L.T.card →
      Motion.Capture A A.card d c := by
  obtain ⟨η,hη,d,c,hc,N,low⟩ := h γ hg
  obtain ⟨d',c',hc',N',high⟩ := high_energy_curve k hk η hη
  refine ⟨max d d',min c c',lt_min hc hc',max N N',?_⟩
  intro A L hn pl many
  rcases lt_or_ge (L.energy : ℝ) (η*(A.card : ℝ)^5) with small|large
  · exact smaller (le_max_left ..) (min_le_left ..)
      (low A L ((le_max_left ..).trans hn) pl many small)
  exact smaller (le_max_right ..) (min_le_right ..)
    (high A L ((le_max_right ..).trans hn) pl large)

theorem bounded_of_low_table {k : ℕ} (hk : 3 ≤ k) (h : LowCapture k) :
    BoundedCapture k := by
  intro δ hδ
  have pos : 0 < (9:ℝ) * (k * ((k-1 : ℕ) : ℝ)) := by
    have : 0 < k-1 := by omega
    positivity
  let γ := 2*δ / (9 * ((k:ℝ) * ((k-1 : ℕ) : ℝ)))
  obtain ⟨d,c,hc,N,finish⟩ := dense_tables hk h γ (by unfold γ;positivity)
  refine ⟨d,c,hc,N,?_⟩
  intro A hn cap many
  obtain ⟨_,_,upper,X,Y,Z,T,x,y,z,xy,xz,yz,sub,ratio,col,f,g,j⟩ :=
    OMA.TripartiteSolution k hk A cap
  let L : Table := ⟨X,Y,Z,T,sub,f,g,j⟩
  apply finish A L hn ⟨cap,x,y,z,xy,xz,yz,col⟩
  have up : (numPairsWithThird A : ℝ) ≤
      (k * ((k-1 : ℕ) : ℝ)) * ((tripleLines A).ncard : ℝ) := by exact_mod_cast upper
  have rr : 2 * ((tripleLines A).ncard : ℝ) ≤ 9 * (T.card : ℝ) := by exact_mod_cast ratio
  have pp : 0 ≤ (k : ℝ) * ((k-1 : ℕ) : ℝ) := by positivity
  change γ*(A.card : ℝ)^2 ≤ T.card
  unfold γ
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  linarith [mul_le_mul_of_nonneg_left rr pp]

theorem erdos_of_low_table (h : LowCapture 4) : type_of% @Erdos101.erdos_101 :=
  erdos_of_weak_four (bounded_of_low_table (by decide) h)

#print axioms high_energy_curve
#print axioms erdos_of_low_table
end OrchardRoots.Energy

import Family
import OMAReductions.R_Green69_green_69_R5

/-!
# The registered high-energy input needs only the aligned-joins criterion

No sparse-pairing assumption is used here. The energy in the public
Green69.green_69.R5.H3 suffices by itself to produce the aligned joins.
-/
namespace OrchardRoots.Energy
open Finset Green69 LatinTable
open scoped Classical

/-- Conditional cubic capture. Only the energy bound is used. -/
theorem high_energy_of_joins (joins : OMA.R_Green69_green_69_R1_H2_R1.H2)
    (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset Pt) (L : Table),
      N ≤ A.card → Planar A k L → δ * (A.card : ℝ)^5 ≤ L.energy →
      ∃ B ⊆ A, c * A.card ≤ B.card ∧ OnCubic B := by
  have hp : 0 < k := by omega
  obtain ⟨m,_,get⟩ := joins k hk
  obtain ⟨c,hc,M,finish⟩ := get (scale δ k m) (scale_pos hδ hp m)
  obtain ⟨N,hN⟩ := exists_nat_gt ((m : ℝ)*k / (δ/4))
  refine ⟨c,hc,max (max N M) 1,?_⟩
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

theorem r5_high_of_joins (joins : OMA.R_Green69_green_69_R1_H2_R1.H2) :
    OMA.R_Green69_green_69_R5.H3 := by
  intro k hk γ c₃ c₄ η _ _ _ hη
  obtain ⟨c,hc,N,finish⟩ := high_energy_of_joins joins k hk η hη
  refine ⟨c,hc,N,?_⟩
  intro A X Y Z T hn cap x y z xy xz yz sub _ col f g j
  dsimp only
  intro _ _ energy _
  let L : Table := ⟨X,Y,Z,T,sub,f,g,j⟩
  refine finish A L hn ⟨cap,x,y,z,xy,xz,yz,col⟩ ?_
  unfold LatinTable.energy weight transitions link rows
  dsimp only [L]
  convert energy using 1
  congr! 20

#print axioms high_energy_of_joins
#print axioms r5_high_of_joins
end OrchardRoots.Energy

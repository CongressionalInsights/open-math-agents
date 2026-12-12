import StraightMatches
import Specified

/-!
# Following one or two sets of coordinates on the same IDs
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial Web OrchardRoots.Cross
open scoped Classical
noncomputable section

variable {I ι J : Type} {A : Finset P} {S T U : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j l : ι}
  {K k D L n : ℕ}

def Reached (S : Finset I) (p : I → P) (D n K : ℕ) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ D ∧ ∃ T ⊆ S, n^2 ≤ K*T.card ∧
    ∀ a ∈ T, value F (p a) = 0

lemma Reached.mono {d : ℕ} (r : Reached T y d n K)
    (sub : T ⊆ S) (dd : d ≤ D) (cost : K ≤ L) : Reached S y D n L := by
  obtain ⟨F,nz,deg,U,ut,m,v⟩ := r
  exact ⟨F,nz,deg.trans dd,U,ut.trans sub,m.trans (Nat.mul_le_mul_right _ cost),v⟩

lemma Reached.agree {p : I → P} (r : Reached T y D n K) (h : ∀ u ∈ T, p u = y u) :
    Reached T p D n K := by
  obtain ⟨F,nz,deg,U,ut,m,v⟩ := r
  exact ⟨F,nz,deg,U,ut,m,fun a ha => by rw [h a (ut ha)]; exact v a ha⟩

theorem base_of_held (ι : Type) [Fintype ι] (k K : ℕ)
    (hk : 0 < k) (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    ∃ d B N : ℕ, ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s →
      Held S y n K 6 → Reached S (fun a => x a i) d n B := by
  obtain ⟨D,uniform⟩ := Local.off_guide (2*k+12) k hk i j l ij il jl
  let r := 2*k+12+1
  let R := price K r
  refine ⟨6+D,R,2*R*r+1,?_⟩
  intro I n A S x z y s big an cap o hy
  obtain ⟨G,gd,T,ts,dt,reg⟩ := hy
  obtain ⟨b,Y,U,ut,du,frame⟩ := Local.many_distinct (o.sub ts) i an (by omega)
    dt G reg r (Nat.le_of_succ_le big)
  obtain ⟨F,nf,fd,van⟩ := uniform G gd b
  have gn : G ≠ 0 := by
    obtain ⟨a,ha⟩ := dense_nonempty (by omega : 0 < n) dt
    intro e
    exact (reg a ha).2 (by simp [e,mark,value])
  refine ⟨G*F,mul_ne_zero gn nf,(totalDegree_mul ..).trans (Nat.add_le_add gd fd),
    U,ut.trans ts,du,?_⟩
  intro a ha
  obtain ⟨fr,sub,size⟩ := frame a ha
  by_cases hz : value G (x a i) = 0
  · exact value_of_dvd (dvd_mul_right ..) hz
  have many : 2*k+12 < (univ.image (Y (x a))).card := by rw [size]; exact Nat.lt_succ_self _
  exact value_of_dvd (dvd_mul_left ..)
    (van _ _ fr ⟨Local.cap_subset cap sub,many,hz⟩)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.base_of_held

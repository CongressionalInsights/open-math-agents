import UsableCapture

/-!
# Two distinct nonpivot roles captured on the same aligned records
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I ι J : Type} {A : Finset P} {S T U : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j l : ι}
  {K k D L n : ℕ}

def Layered (A : Finset P) (S : Finset I) (u : Fin 3 → I → ι → P) (y : I → P) :=
  ∀ a b, a ≠ b → Paired A S (u a) (u b) y

def ReadyAt (S : Finset I) (u : Fin 3 → I → ι → P) (i : ι) :=
  ∀ a, ∀ j ∈ S, Usable (u a j) i

def Double (S : Finset I) (u : Fin 3 → I → ι → P) (i : ι) (D n K : ℕ) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ D ∧ ∃ a b : Fin 3, a ≠ b ∧
    ∃ T ⊆ S, n^2 ≤ K*T.card ∧ ∀ t ∈ T, value F (u a t i) = 0 ∧ value F (u b t i) = 0

variable {u : Fin 3 → I → ι → P}

lemma Layered.sub (h : Layered A S u y) (t : T ⊆ S) : Layered A T u y :=
  fun a b ne => (h a b ne).sub t

lemma Double.mono {d : ℕ} (h : Double T u i d n K)
    (sub : T ⊆ S) (dd : d ≤ D) (cost : K ≤ L) : Double S u i D n L := by
  obtain ⟨F,nz,deg,a,b,q,U,ut,m,v⟩ := h
  exact ⟨F,nz,deg.trans dd,a,b,q,U,ut.trans sub,m.trans (Nat.mul_le_mul_right _ cost),v⟩

lemma combine {a b : Fin 3} {F : Curve} {d : ℕ} (nz : F ≠ 0) (deg : F.totalDegree ≤ d)
    (vt : T ⊆ S) (v : ∀ t ∈ T, value F (u a t i) = 0)
    (ab : a ≠ b) (w : Reached T (fun t => u b t i) D n K) :
    Double S u i (d+D) n K := by
  obtain ⟨G,ng,e,U,ut,m,z⟩ := w
  exact ⟨F*G,mul_ne_zero nz ng,(totalDegree_mul ..).trans (Nat.add_le_add deg e),
    a,b,ab,U,ut.trans vt,m,fun t h => ⟨value_of_dvd (dvd_mul_right ..) (v _ (ut h)),
      value_of_dvd (dvd_mul_left ..) (z t h)⟩⟩

theorem double_at (ι : Type) [Fintype ι] (m : 7 ≤ Fintype.card ι)
    (k K : ℕ) (hk : 0 < k) (hp : 0 < K) (i : ι) :
    ∃ D B N : ℕ, 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {u : Fin 3 → I → ι → P} {y : I → P},
      N ≤ n → A.card ≤ n → Capped A k → Layered A S u y → n^2 ≤ K*S.card →
      ReadyAt S u i → Double S u i D n B := by
  obtain ⟨D,B,N,bp,first⟩ := reach_either ι m k K hk hp i
  obtain ⟨d,L,M,lp,second⟩ := reach_either ι m k B hk bp i
  refine ⟨D+d,L,max N M,lp,?_⟩
  intro I n A S u y big an cap o mass ready
  have step (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (r : Reached S (fun t => u a t i) D n B) : Double S u i (D+d) n L := by
    obtain ⟨F,nz,e,T,ts,mt,v⟩ := r
    rcases second (by omega) an cap ((o b c bc).sub ts) mt
      (fun j h => ready b j (ts h)) (fun j h => ready c j (ts h)) with rb|rc
    · exact combine nz e ts v ab rb
    exact combine nz e ts v ac rc
  rcases first (by omega) an cap (o 0 1 (by decide)) mass (ready 0) (ready 1) with h|h
  · exact step 0 1 2 (by decide) (by decide) (by decide) h
  exact step 1 0 2 (by decide) (by decide) (by decide) h

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.double_at

import AdaptiveApexHalfTurn

namespace OMA.S_mo_286155.AdaptiveApex

open TrapezoidBase MirrorInteriorLeg

/-- A lower clearance bound for the unfolded chord, measured from the
intersection of the left and lower horizontal supports. -/
noncomputable def halfTurnRadius (k : ℝ) : ℝ :=
  3*k/40-19/48

/-- The nearly opposite copies of the source and apex still have
positive clearance from the center along their entire joining chord. -/
theorem near_half_turn_chord_radius_in_sector {k phase radius : ℝ} {z : Point} (large : 24≤k)
    (west : -(k+6)≤z.1) (east : z.1≤-19*k/20)
    (phaseLo : 1≤phase) (phaseHi : phase≤9*k/50)
    (south : phase+3/20≤z.2) (north : z.2≤phase+14/5)
    (rPos : 0≤radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6) (t : ℝ) :
    (radius)^2 < dot (blend (k,-1) z t) (blend (k,-1) z t) := by
  let a : Point := (k,-1)
  let d : Point := (z.1-k,z.2+1)
  let w := blend a z t
  have kPos : 0<k := by linarith only [large]
  have kSquare : 0<k*k := mul_pos kPos kPos
  have ax : -(9/4)*k≤d.1 ∧ d.1≤0 := by
    dsimp [d]
    constructor <;> linarith only [west,east,kPos,large]
  have ay : 0≤d.2 ∧ d.2≤(17/50)*k := by
    dsimp [d]
    constructor <;> linarith only [south,north,phaseLo,phaseHi,kPos,large]
  have dxSq := mul_nonneg (show 0≤9/4*k+d.1 by linarith only [ax.1])
    (show 0≤9/4*k-d.1 by linarith only [ax.2,kPos])
  have dySq := mul_nonneg (sub_nonneg.mpr ay.2) (add_nonneg (show 0≤17/50*k by positivity) ay.1)
  have direction : dot d d≤(57*k/25)^2 := by
    dsimp only [dot]
    nlinarith only [dxSq,dySq,kSquare]
  have determinant : orientedArea w d=orientedArea a z := by
    dsimp [w,a,d,blend,orientedArea]
    ring
  have area : radius*(57*k/25)<orientedArea a z := by
    have vz := mul_le_mul_of_nonneg_left south kPos.le
    dsimp [a,orientedArea]
    nlinarith only [vz,west,clearance]
  have identity : dot w w*dot d d=(orientedArea w d)^2+(dot w d)^2 := by
    dsimp only [dot,orientedArea]
    ring
  have dPos : 0≤dot d d := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have cPos : 0≤(radius)^2 := sq_nonneg _
  have squared : ((radius)*(57*k/25))^2<(orientedArea a z)^2 := by
    have dBound : 0≤57*k/25 := by positivity
    have gap := mul_pos (sub_pos.mpr area)
      (show 0<orientedArea a z+(radius)*(57*k/25) by
        linarith only [area,mul_nonneg rPos dBound])
    nlinarith only [gap]
  change (radius)^2<dot w w
  by_contra! small
  rw [determinant] at identity
  have upper := (mul_le_mul_of_nonneg_right small dPos).trans
    (mul_le_mul_of_nonneg_left direction cPos)
  rw [←mul_pow] at upper
  linarith only [upper,identity,squared,sq_nonneg (dot w d)]

theorem near_half_turn_chord_radius_at_phase {k phase radius : ℝ} {z : Point} (large : 24≤k)
    (west : -(k+6)≤z.1) (east : z.1≤-19*k/20)
    (phaseLo : 4≤phase) (phaseHi : phase≤9*k/50)
    (south : phase+3/20≤z.2) (north : z.2≤phase+14/5)
    (rPos : 0≤radius) (clearance : radius*(57*k/25)<k*phase-(17/20)*k-6) (t : ℝ) :
    (radius)^2 < dot (blend (k,-1) z t) (blend (k,-1) z t) :=
  near_half_turn_chord_radius_in_sector large west east (by linarith only [phaseLo])
    phaseHi south north rPos clearance t

theorem near_half_turn_chord_radius {k : ℝ} {z : Point} (large : 24≤k)
    (west : -(k+6)≤z.1) (east : z.1≤-19*k/20)
    (south : 9*k/50+3/20≤z.2) (north : z.2≤9*k/50+14/5) (t : ℝ) :
    (halfTurnRadius k)^2 < dot (blend (k,-1) z t) (blend (k,-1) z t) := by
  have kPos : 0≤k := by linarith only [large]
  have growth := mul_nonneg kPos (sub_nonneg.mpr large)
  exact near_half_turn_chord_radius_at_phase large west east (by linarith only [large]) le_rfl south north
    (by unfold halfTurnRadius; linarith only [large])
    (by unfold halfTurnRadius; nlinarith only [growth,large]) t

/-- The final reflection points sufficiently far right to dominate
the vertical component for every opposing tilt up to 10.7. -/
theorem near_half_turn_signed_departure_bounds {k phase : ℝ} {z : Point} {m : Mirror} (large : 24≤k)
    (line : side m (-k) 0) (west : -(k+6)≤z.1) (east : z.1≤-19*k/20)
    (phaseLo : 1≤phase)
    (south : phase+3/20≤z.2) (north : z.2≤phase+14/5) :
    let v := reflected m (k-z.1,-(1+z.2))
    (3861/2000:ℝ)*k≤v.1 ∧ v.2≤phase ∧
      (99/100)*(1+phase+3/20)-(4+6*pairSin k)≤v.2 := by
  dsimp only
  let c := pairCos k
  let s := pairSin k
  let a := k-z.1
  let b := 1+z.2
  have kPos : 0<k := by linarith only [large]
  have growth := mul_nonneg kPos.le (sub_nonneg.mpr large)
  have den := AcuteCapRates.denom_pos k
  have cLo : 99/100≤c := (le_div_iff₀ den).mpr (by nlinarith only [growth,large])
  have cHi : c≤1 := (div_le_iff₀ den).mpr (by linarith)
  have sPos : 0≤s := (div_pos (by linarith only [kPos]) den).le
  have sk : s*k≤2 := by
    dsimp [s,pairSin]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ den).mpr (by nlinarith)
  have aLo : 39*k/20≤a := by dsimp [a]; linarith only [east]
  have aHi : a≤2*k+6 := by dsimp [a]; linarith only [west]
  have aPos : 0≤a := by linarith only [aLo,kPos]
  have bPos : 0≤b := by dsimp [b]; linarith only [south,phaseLo]
  have bHi : b≤1+phase+14/5 := by dsimp [b]; linarith only [north]
  have data : reflected m (a,-b)=(c*a+s*b,c*b-s*a) := by
    rw [AcuteCapRates.reflection line]
    unfold c s pairCos pairSin AcuteCapRates.turn AcuteCapRates.kick
    apply Prod.ext <;> dsimp <;> field_simp [den.ne'] <;> ring
  change (3861/2000:ℝ)*k≤(reflected m (a,-b)).1 ∧ (reflected m (a,-b)).2≤phase ∧
    (99/100)*(1+phase+3/20)-(4+6*s)≤(reflected m (a,-b)).2
  rw [data]
  have sa : s*a≤4+6*s := by
    have cap := mul_le_mul_of_nonneg_left aHi sPos
    nlinarith only [cap,sk]
  have cb : c*b≤1+phase+14/5 :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right cHi bPos : c*b≤b).trans bHi
  have skLo : 199/100≤s*k := by
    dsimp [s,pairSin]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ den).mpr (by nlinarith only [large,growth])
  have saLo : 19/5≤s*a := by
    have scale := mul_le_mul_of_nonneg_left aLo sPos
    nlinarith only [scale,skLo]
  have bLo : 1+phase+3/20≤b := by dsimp [b]; linarith only [south]
  have cbLo : (99/100)*(1+phase+3/20)≤c*b :=
    (mul_le_mul_of_nonneg_left bLo (by norm_num)).trans (mul_le_mul_of_nonneg_right cLo bPos)
  have lower : (99/100)*(39*k/20)≤c*a :=
    (mul_le_mul_of_nonneg_left aLo (by norm_num)).trans (mul_le_mul_of_nonneg_right cLo aPos)
  exact ⟨by linarith only [lower,mul_nonneg sPos bPos],
    by linarith only [cb,saLo],by linarith only [cbLo,sa]⟩

theorem near_half_turn_departure_bounds {k phase : ℝ} {z : Point} {m : Mirror} (large : 24≤k)
    (line : side m (-k) 0) (west : -(k+6)≤z.1) (east : z.1≤-19*k/20)
    (phaseLo : 4≤phase)
    (south : phase+3/20≤z.2) (north : z.2≤phase+14/5) :
    let v := reflected m (k-z.1,-(1+z.2))
    (3861/2000:ℝ)*k≤v.1 ∧ |v.2|≤phase := by
  dsimp only
  let v := reflected m (k-z.1,-(1+z.2))
  have limits := near_half_turn_signed_departure_bounds large line west east
    (by linarith only [phaseLo]) south north
  have sHi : pairSin k≤1/12 := (div_le_iff₀ (AcuteCapRates.denom_pos k)).mpr (by
    nlinarith only [mul_nonneg (show 0≤k by linarith only [large]) (sub_nonneg.mpr large)])
  have nonneg : 0≤v.2 := by
    linarith only [limits.2.2,phaseLo,sHi]
  change (3861/2000:ℝ)*k≤v.1 ∧ |v.2|≤phase
  rw [abs_of_nonneg nonneg]
  exact ⟨limits.1,limits.2.1⟩

theorem near_half_turn_departure_at_phase {k phase : ℝ} {z : Point} {m : Mirror} (large : 24≤k)
    (line : side m (-k) 0) (west : -(k+6)≤z.1) (east : z.1≤-19*k/20)
    (phaseLo : 4≤phase) (phaseHi : phase≤9*k/50)
    (south : phase+3/20≤z.2) (north : z.2≤phase+14/5) :
    let v := reflected m (k-z.1,-(1+z.2))
    (107/10:ℝ)*|v.2|<v.1 := by
  dsimp only
  obtain ⟨right,vertical⟩ := near_half_turn_departure_bounds large line west east phaseLo south north
  have bound := mul_le_mul_of_nonneg_left (vertical.trans phaseHi) (by norm_num : 0≤(107/10:ℝ))
  linarith only [bound,right,large]

theorem near_half_turn_departure {k : ℝ} {z : Point} {m : Mirror} (large : 24≤k)
    (line : side m (-k) 0) (west : -(k+6)≤z.1) (east : z.1≤-19*k/20)
    (south : 9*k/50+3/20≤z.2) (north : z.2≤9*k/50+14/5) :
    let v := reflected m (k-z.1,-(1+z.2))
    (107/10:ℝ)*|v.2|<v.1 :=
  near_half_turn_departure_at_phase large line west east
    (by linarith only [large]) le_rfl south north

#print axioms near_half_turn_chord_radius_in_sector
#print axioms near_half_turn_chord_radius_at_phase
#print axioms near_half_turn_signed_departure_bounds
#print axioms near_half_turn_departure_bounds
#print axioms near_half_turn_departure_at_phase
#print axioms near_half_turn_chord_radius
#print axioms near_half_turn_departure

end OMA.S_mo_286155.AdaptiveApex

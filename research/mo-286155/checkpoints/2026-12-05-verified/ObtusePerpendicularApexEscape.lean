import ObtuseInteriorBelow

namespace OMA.S_mo_286155.ObtusePerpendicularApexEscape

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions MirrorWordUnfold
open ObtuseDirectTipAim ObtuseTiltOnlyTermination ObtuseMixedTiltReturn

private theorem apex_tilt_clear {m : Mirror} {q t : ℝ} {v : Point} (line : side m q 0) :
    ¬ClosedContact (⟨(0,0),v⟩ : Ray) m t := by
  intro hit
  have on := side_at_closed_point line hit.2.1
  rw [sideValue_advance,show sideValue q (0,0)=0 by simp [sideValue],zero_add] at on
  exact (mul_ne_zero hit.1.ne' (nonzero_support_rate line hit.2.2)) on

/-- This directional inequality survives horizontal reflections and
keeps the ray on the same side of the opposite support. -/
private def OutwardDirection (q : ℝ) (v : Point) : Prop :=
  q*q*|v.2|≤q*v.1

private theorem away_from_support {q : ℝ} {v : Point} (out : OutwardDirection q v) :
    0≤q*sideValue q v := by
  have bound := mul_le_mul_of_nonneg_left (le_abs_self v.2) (mul_self_nonneg q)
  dsimp [sideValue,OutwardDirection] at out ⊢
  nlinarith only [bound,out]

private theorem horizontal_keeps_direction {m : Mirror} {q H : ℝ} {v : Point}
    (line : base m H) (out : OutwardDirection q v) :
    OutwardDirection q (reflected m v) := by
  have turn := reflected_base line v.1 v.2
  rw [Prod.eta] at turn
  simpa only [OutwardDirection,turn,abs_neg] using out

private theorem tilt_keeps_direction {m : Mirror} {p q : ℝ} {v : Point}
    (line : side m p 0)
    (out : OutwardDirection q v) (incoming : q*sideValue p v<0) :
    OutwardDirection q (reflected m v) := by
  let kick := AcuteCapRates.kick p v.1 v.2
  let w := reflected m v
  have turn := AcuteCapRates.reflection line v.1 v.2
  rw [Prod.eta] at turn
  have x : w.1=v.1+kick := congrArg Prod.fst turn
  have plus : 0<q*kick := by
    have law : q*kick=(-2*(q*sideValue p v))/(1+p*p) := by
      dsimp [kick,AcuteCapRates.kick,sideValue]
      ring
    rw [law]
    exact div_pos (by linarith only [incoming]) (AcuteCapRates.denom_pos p)
  have growing : q*v.1<q*w.1 := by rw [x,mul_add]; linarith only [plus]
  have nonnegative : 0≤q*v.1 := (mul_nonneg (mul_self_nonneg q) (abs_nonneg v.2)).trans out
  have squares : v.1*v.1<w.1*w.1 := by
    have gap := sub_pos.mpr growing
    have sum := add_pos_of_pos_of_nonneg (nonnegative.trans_lt growing) nonnegative
    have scaled : 0<(q*q)*(w.1*w.1-v.1*v.1) := by
      calc
        0 < (q*w.1-q*v.1)*(q*w.1+q*v.1) := mul_pos gap sum
        _ = _ := by ring
    exact sub_pos.mp (pos_of_mul_pos_right scaled (mul_self_nonneg q))
  have energy : w.1*w.1+w.2*w.2=v.1*v.1+v.2*v.2 :=
    ObtuseReturnPressure.conserve_motion m v
  have reduced : |w.2|≤|v.2| := by
    by_contra! greater
    have more : |v.2| * |v.2| < |w.2| * |w.2| :=
      mul_self_lt_mul_self (abs_nonneg _) greater
    rw [←abs_mul,abs_of_nonneg (mul_self_nonneg v.2),
      ←abs_mul,abs_of_nonneg (mul_self_nonneg w.2)] at more
    linarith only [energy,squares,more]
  exact (mul_le_mul_of_nonneg_left reduced (mul_self_nonneg q)).trans (out.trans growing.le)

private theorem oriented_coordinate_bound (q : ℝ) (m : Mirror) {z : Point}
    (member : z∈m.closedSegment) :
    q*z.1≤max (q*m.startPoint.1) (q*m.endPoint.1) := by
  obtain ⟨u,lo,hi,rfl⟩ := member
  let a := q*m.startPoint.1
  let b := q*m.endPoint.1
  change q*(m.startPoint.1+u*(m.endPoint.1-m.startPoint.1))≤max a b
  have blend : q*(m.startPoint.1+u*(m.endPoint.1-m.startPoint.1))=(1-u)*a+u*b := by dsimp [a,b]; ring
  rw [blend]
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left (le_max_right a b) lo)).trans (by ring_nf; exact le_rfl)

/-- An exterior ray that points away with sufficient horizontal
speed escapes. The starting point may be on a cap or at any point
on the exterior side of the opposite support and the wedge side of
the remaining tilted support. -/
theorem outward_ray_escapes {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K : ℝ} {a : Ray} (aperture : 0<q*(q-p))
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) (layout : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (positive : 0<H) (levels : H<K) (moving : a.direction≠(0,0))
    (startsOutside : 0≤q*sideValue q a.origin) (startsAcross : 0≤q*sideValue p a.origin)
    (initialOut : q*q*|a.direction.2|≤q*a.direction.1) :
    EscapesWithReflectingTips ms a := by
  have qNe : q≠0 := by intro zero; simp [zero] at aperture
  have qSquare : 0<q*q := mul_self_pos.mpr qNe
  have high : 0<K := positive.trans levels
  by_contra trapped
  obtain ⟨r,i,t,start,steps⟩ := ObtuseReflectingSwitchDepth.closed_infinite_path moving trapped
  have consecutive (j : ℕ) : i j≠i (j+1) :=
    ObtuseRepeatedTrimming.trace_consecutive_distinct r i t steps j
  have member (j : ℕ) : (r (j+1)).origin∈(ms (i j)).closedSegment := by
    rw [(steps j).2]
    exact (steps j).1.1.2.1
  have originStep (j : ℕ) : (r (j+1)).origin=advance (r j).origin (r j).direction (t j) := by
    rw [(steps j).2]
    rfl
  have orientedStep (j : ℕ) :
      q*sideValue q (r (j+1)).origin=
        q*sideValue q (r j).origin+t j*(q*sideValue q (r j).direction) := by
    rw [originStep,sideValue_advance]
    ring
  have missesOpposite (j : ℕ) (outside : 0≤q*sideValue q (r j).origin)
      (cone : OutwardDirection q (r j).direction) : i j≠Q := by
    intro onQ
    have hit := (steps j).1.1
    rw [onQ] at hit
    have contact := side_at_closed_point right hit.2.1
    rw [sideValue_advance] at contact
    have weighted := congrArg (fun z : ℝ => q*z) contact
    have rateNe := mul_ne_zero qNe (nonzero_support_rate right hit.2.2)
    have rate := lt_of_le_of_ne (away_from_support cone) rateNe.symm
    have flight := mul_pos hit.1 rate
    nlinarith only [weighted,outside,flight]
  have physical (j : ℕ) : 0≤q*sideValue q (r j).origin ∧
      OutwardDirection q (r j).direction ∧ ∀ k≤j, i k≠Q := by
    induction j with
    | zero =>
      have on : 0≤q*sideValue q (r 0).origin := by rw [start]; exact startsOutside
      have cone : OutwardDirection q (r 0).direction := start.symm ▸ initialOut
      exact ⟨on,cone,fun k hk => by
        rw [Nat.eq_zero_of_le_zero hk]
        exact missesOpposite 0 on cone⟩
    | succ j ih =>
      obtain ⟨outside,cone,prior⟩ := ih
      have nextOutside : 0≤q*sideValue q (r (j+1)).origin := by
        rw [orientedStep]
        exact add_nonneg outside (mul_nonneg (steps j).1.1.1.le (away_from_support cone))
      have nextCone : OutwardDirection q (r (j+1)).direction := by
        have direction : (r (j+1)).direction=reflected (ms (i j)) (r j).direction := by
          rw [(steps j).2]
          rfl
        rw [direction]
        rcases layout (i j) with onP | onQ | onC | onD
        · rw [onP]
          have pSide : 0≤q*sideValue p (r j).origin := by
            cases j with
            | zero => rw [start]; exact startsAcross
            | succ k =>
              have prev := member k
              have posY : 0<(r (k+1)).origin.2 := by
                rcases layout (i k) with prevP | prevQ | prevC | prevD
                · exact (consecutive k (prevP.trans onP.symm)).elim
                · exact (prior k (Nat.le_succ k) prevQ).elim
                · rw [prevC] at prev
                  rw [level_at_closed_point near prev]
                  exact positive
                · rw [prevD] at prev
                  rw [level_at_closed_point far prev]
                  exact high
              have relation : q*sideValue p (r (k+1)).origin=
                  q*sideValue q (r (k+1)).origin+(q*(q-p))*(r (k+1)).origin.2 := by
                dsimp [sideValue]
                ring
              rw [relation]
              exact add_nonneg outside (mul_nonneg aperture.le posY.le)
          have on := member j
          rw [onP] at on
          have hits := side_at_closed_point left on
          rw [originStep,sideValue_advance] at hits
          have cross : t j*(q*sideValue p (r j).direction)= -(q*sideValue p (r j).origin) := by
            have weighted := congrArg (fun z : ℝ => q*z) hits
            nlinarith only [weighted]
          have toward : q*sideValue p (r j).direction<0 := by
            have contact := (steps j).1.1
            rw [onP] at contact
            have normal := mul_ne_zero qNe (nonzero_support_rate left contact.2.2)
            apply lt_of_le_of_ne _ normal
            by_contra! positive
            exact (mul_pos contact.1 positive).not_ge (cross ▸ neg_nonpos.mpr pSide)
          exact tilt_keeps_direction left cone toward
        · exact (prior j le_rfl onQ).elim
        · rw [onC]
          exact horizontal_keeps_direction near cone
        · rw [onD]
          exact horizontal_keeps_direction far cone
      refine ⟨nextOutside,nextCone,fun k hk => ?_⟩
      rcases lt_or_eq_of_le hk with earlier | same
      · exact prior k (Nat.lt_succ_iff.mp earlier)
      · exact same.symm ▸ missesOpposite (j+1) nextOutside nextCone
  have contactLevel (j : ℕ) :
      (i j=P ∧ (r (j+1)).origin.2≤0) ∨
      (i j=C ∧ (r (j+1)).origin.2=H) ∨ (i j=D ∧ (r (j+1)).origin.2=K) := by
    have outside := (physical (j+1)).1
    have on := member j
    rcases layout (i j) with onP | onQ | onC | onD
    · rw [onP] at on
      have x : (r (j+1)).origin.1=p*(r (j+1)).origin.2 := sub_eq_zero.mp (side_at_closed_point left on)
      have scaled : q*sideValue q (r (j+1)).origin= -((q*(q-p))*(r (j+1)).origin.2) := by
        dsimp [sideValue]
        rw [x]
        ring
      rw [scaled] at outside
      exact .inl ⟨onP,nonpos_of_mul_nonpos_right (neg_nonneg.mp outside) aperture⟩
    · exact ((physical j).2.2 j le_rfl onQ).elim
    · rw [onC] at on
      exact .inr (.inl ⟨onC,level_at_closed_point near on⟩)
    · rw [onD] at on
      exact .inr (.inr ⟨onD,level_at_closed_point far on⟩)
  let δ := min H (K-H)
  have δPos : 0<δ := lt_min positive (sub_pos.mpr levels)
  have alt (j : ℕ) : δ≤|(r (j+1+1)).origin.2-(r (j+1)).origin.2| := by
    rcases contactLevel j with ⟨jP,jLow⟩ | ⟨jC,jNear⟩ | ⟨jD,jFar⟩ <;>
      rcases contactLevel (j+1) with ⟨kP,kLow⟩ | ⟨kC,kNear⟩ | ⟨kD,kFar⟩
    · exact (consecutive j (jP.trans kP.symm)).elim
    · rw [kNear]
      exact (min_le_left H (K-H)).trans ((by linarith only [jLow] : H≤H-(r (j+1)).origin.2).trans (le_abs_self _))
    · rw [kFar]
      exact (min_le_left H (K-H)).trans ((by linarith only [jLow,levels] : H≤K-(r (j+1)).origin.2).trans (le_abs_self _))
    · rw [jNear]
      exact (min_le_left H (K-H)).trans ((by linarith only [kLow] : H≤ -((r (j+1+1)).origin.2-H)).trans (neg_le_abs _))
    · exact (consecutive j (jC.trans kC.symm)).elim
    · rw [jNear,kFar]
      exact (min_le_right H (K-H)).trans (le_abs_self _)
    · rw [jFar]
      exact (min_le_left H (K-H)).trans ((by linarith only [kLow,levels] : H≤ -((r (j+1+1)).origin.2-K)).trans (neg_le_abs _))
    · rw [jFar,kNear]
      exact (min_le_right H (K-H)).trans ((by ring_nf; exact le_rfl : K-H≤ -(H-K)).trans (neg_le_abs _))
    · exact (consecutive j (jD.trans kD.symm)).elim
  let gain := (q*q)*δ
  have gainPos : 0<gain := mul_pos qSquare δPos
  let x := fun j => q*(r (j+1)).origin.1
  have lengthStep (j : ℕ) : gain≤x (j+1)-x j := by
    have yStep : (r (j+1+1)).origin.2-(r (j+1)).origin.2=t (j+1)*(r (j+1)).direction.2 := by
      rw [originStep (j+1)]
      dsimp [advance]
      ring
    have xStep : x (j+1)-x j=t (j+1)*(q*(r (j+1)).direction.1) := by
      dsimp [x]
      rw [originStep (j+1)]
      dsimp [advance]
      ring
    have cone := (physical (j+1)).2.1
    change q*q*|(r (j+1)).direction.2|≤q*(r (j+1)).direction.1 at cone
    rw [xStep]
    calc
      _ ≤ (q*q)*|(r (j+1+1)).origin.2-(r (j+1)).origin.2| :=
        mul_le_mul_of_nonneg_left (alt j) qSquare.le
      _ = t (j+1)*(q*q*|(r (j+1)).direction.2|) := by
        rw [yStep,abs_mul,abs_of_pos (steps (j+1)).1.1.1]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cone (steps (j+1)).1.1.1.le
  let endpointBound := fun k => max (q*(ms k).startPoint.1) (q*(ms k).endPoint.1)
  let B := max (endpointBound P) (max (endpointBound C) (endpointBound D))
  have bounded (j : ℕ) : x j≤B := by
    have cap := oriented_coordinate_bound q (ms (i j)) (member j)
    have bounds := contactLevel j
    rcases bounds with ⟨onP,_⟩ | ⟨onC,_⟩ | ⟨onD,_⟩
    · rw [onP] at cap
      exact cap.trans (le_max_left _ _)
    · rw [onC] at cap
      exact cap.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [onD] at cap
      exact cap.trans ((le_max_right _ _).trans (le_max_right _ _))
  have growth (j : ℕ) : x 0+(j:ℝ)*gain≤x j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih,lengthStep j]
  obtain ⟨j,big⟩ := exists_nat_gt ((B-x 0)/gain)
  have impossible := (div_lt_iff₀ gainPos).mp big
  linarith only [impossible,bounded j,growth j]

/-- A ray leaving the apex on the exterior side of the opposite tilt
escapes, even when one or both horizontal spans extend outside the
wedge. Its oriented horizontal progress cannot be reversed by any
subsequent contact. -/
theorem outward_apex_rebound_escapes {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K : ℝ} {v : Point} (aperture : 0<q*(q-p))
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) (layout : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (positive : 0<H) (levels : H<K) (moving : v≠(0,0)) (outward : 0≤q*sideValue q v) :
    EscapesWithReflectingTips ms ⟨(0,0),v⟩ := by
  have high : 0<K := positive.trans levels
  by_cases rising : 0<v.2
  swap
  · have noCap {m : Mirror} {h t : ℝ} (line : base m h) (pos : 0<h) :
        ¬ClosedContact (⟨(0,0),v⟩ : Ray) m t := by
      intro hit
      have y := level_at_closed_point line hit.2.1
      change 0+t*v.2=h at y
      linarith only [y,pos,mul_nonpos_of_nonneg_of_nonpos hit.1.le (le_of_not_gt rising)]
    refine ⟨[],_,.nil _,moving,?_⟩
    intro i t hit
    rcases layout i with rfl | rfl | rfl | rfl
    · exact apex_tilt_clear left hit
    · exact apex_tilt_clear right hit
    · exact noCap near positive hit
    · exact noCap far high hit
  have initialOut : OutwardDirection q v := by
    unfold OutwardDirection
    rw [abs_of_pos rising]
    dsimp [sideValue] at outward
    nlinarith only [outward]
  exact outward_ray_escapes aperture left right near far layout positive levels moving
    (by simp [sideValue]) (by simp [sideValue]) initialOut

/-- The exterior rebound lemma in the perpendicular case. -/
theorem perpendicular_outward_apex_rebound_escapes {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K : ℝ} {v : Point} (perp : 1+p*q=0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) (layout : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (positive : 0<H) (levels : H<K) (outward : 0<q*sideValue q v) :
    EscapesWithReflectingTips ms ⟨(0,0),v⟩ := by
  have aperture : 0<q*(q-p) := by nlinarith only [perp,mul_self_nonneg q]
  have moving : v≠(0,0) := by intro zero; rw [zero] at outward; simp [sideValue] at outward
  exact outward_apex_rebound_escapes aperture left right near far layout positive levels moving outward.le

/-- The apex aim escapes whenever an apex reflection, if present,
points along or outside the opposite tilted support. The two source
inequalities are exact tests for that direction under reflection. -/
theorem apex_aim_escapes_of_outward_at_or_below {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K x y : ℝ} (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) (levels : H<K)
    (height : 0<y) (below : y≤H) (insideP : p*y<x) (insideQ : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (leftExit : (0,0)∈(ms P).closedSegment →
      0≤q*y-x-reentryFactor q p*(x-p*y))
    (rightExit : (0,0)∈(ms Q).closedSegment →
      0≤x-p*y-reentryFactor p q*(q*y-x)) :
    EscapesWithReflectingTips ms ⟨(x,y),(-x,-y)⟩ := by
  let r : Ray := ⟨(x,y),(-x,-y)⟩
  have apex : advance r.origin r.direction 1=(0,0) := by
    apply Prod.ext <;> dsimp [advance,r] <;> ring
  have towardP : sideValue p r.direction<0 := by dsimp [sideValue,r]; linarith only [insideP]
  have towardQ : 0<sideValue q r.direction := by dsimp [sideValue,r]; linarith only [insideQ]
  have onlyApex {m : Mirror} {k u : ℝ} (line : side m k 0)
      (initial : x-k*y≠0) (hit : ClosedContact r m u) : u=1 := by
    have contact := side_at_closed_point line hit.2.1
    have form : sideValue k (advance r.origin r.direction u)=(1-u)*(x-k*y) := by
      dsimp [advance,sideValue,r]
      ring
    rw [form] at contact
    exact (sub_eq_zero.mp ((mul_eq_zero.mp contact).resolve_right initial)).symm
  have capClear {m : Mirror} {level : ℝ} (line : base m level) (high : y≤level) (u : ℝ) :
      ¬ClosedContact r m u := by
    intro hit
    have on := level_at_closed_point line hit.2.1
    change y+u*(-y)=level at on
    linarith only [on,high,mul_neg_of_pos_of_neg hit.1 (neg_neg_of_pos height)]
  have noEarlier (i : Fin n) (u : ℝ) (early : u<1) : ¬ClosedContact r (ms i) u := by
    intro hit
    rcases complete i with rfl | rfl | rfl | rfl
    · exact early.ne (onlyApex left (sub_pos.mpr insideP).ne' hit)
    · exact early.ne (onlyApex right (sub_neg.mpr insideQ).ne hit)
    · exact capClear near below u hit
    · exact capClear far (below.trans levels.le) u hit
  have order : p<q := by
    by_contra! reversed
    exact (insideP.trans insideQ).not_ge (mul_le_mul_of_nonneg_right reversed height.le)
  have qPos : 0<q := by
    by_contra! no
    have nonnegative := mul_nonneg_of_nonpos_of_nonpos (order.le.trans no) no
    linarith only [wide,nonnegative]
  have pNeg : p<0 := by
    by_contra! no
    have nonnegative := mul_nonneg no qPos.le
    linarith only [wide,nonnegative]
  have positive : 0<H := height.trans_le below
  have movingReflection (m : Mirror) : reflected m r.direction≠(0,0) := by
    intro zero
    have energy := ObtuseReturnPressure.conserve_motion m r.direction
    rw [zero] at energy
    dsimp [dot,r] at energy
    nlinarith only [energy,mul_self_nonneg x,mul_pos height height]
  by_cases onP : (0,0)∈(ms P).closedSegment
  · let v := reflected (ms P) r.direction
    have normal : sideValue q v=q*y-x-reentryFactor q p*(x-p*y) := by
      change sideValue q (reflected (ms P) r.direction)=_
      rw [cross_rate_on_reflection left]
      dsimp [r,sideValue,AcuteCapRates.kick,reentryFactor]
      ring
    have outside : 0≤sideValue q v := normal ▸ leftExit onP
    have first : ClosedFirst ms r P 1 :=
      ⟨⟨zero_lt_one,apex.symm ▸ onP,transverse_to_tilt left towardP.ne⟩,noEarlier⟩
    apply ObtuseDirectTipEscape.reflect_and_escape first
    have after : afterHit r (ms P) 1=(⟨(0,0),v⟩ : Ray) := by
      change (⟨advance r.origin r.direction 1,v⟩ : Ray)=_
      rw [apex]
    rw [after]
    exact outward_apex_rebound_escapes (mul_pos qPos (sub_pos.mpr order))
      left right near far complete positive levels (movingReflection (ms P))
      (mul_nonneg qPos.le outside)
  by_cases onQ : (0,0)∈(ms Q).closedSegment
  · let v := reflected (ms Q) r.direction
    have normal : sideValue p v= -(x-p*y-reentryFactor p q*(q*y-x)) := by
      change sideValue p (reflected (ms Q) r.direction)=_
      rw [cross_rate_on_reflection right]
      dsimp [r,sideValue,AcuteCapRates.kick,reentryFactor]
      ring
    have outside : sideValue p v≤0 := normal ▸ neg_nonpos.mpr (rightExit onQ)
    have first : ClosedFirst ms r Q 1 :=
      ⟨⟨zero_lt_one,apex.symm ▸ onQ,transverse_to_tilt right towardQ.ne'⟩,noEarlier⟩
    apply ObtuseDirectTipEscape.reflect_and_escape first
    have after : afterHit r (ms Q) 1=(⟨(0,0),v⟩ : Ray) := by
      change (⟨advance r.origin r.direction 1,v⟩ : Ray)=_
      rw [apex]
    have layout (j : Fin n) : j=Q ∨ j=P ∨ j=C ∨ j=D := by
      rcases complete j with h | h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    rw [after]
    exact outward_apex_rebound_escapes (mul_pos_of_neg_of_neg pNeg (sub_neg.mpr order))
      right left near far layout positive levels (movingReflection (ms Q))
      (mul_nonneg_of_nonpos_of_nonpos pNeg.le outside)
  refine ⟨[],r,.nil _,fun zero => (neg_ne_zero.mpr height.ne') (congrArg Prod.snd zero),?_⟩
  intro i u hit
  rcases complete i with rfl | rfl | rfl | rfl
  · have member := hit.2.1
    rw [onlyApex left (sub_pos.mpr insideP).ne' hit,apex] at member
    exact onP member
  · have member := hit.2.1
    rw [onlyApex right (sub_neg.mpr insideQ).ne hit,apex] at member
    exact onQ member
  · exact capClear near below u hit
  · exact capClear far (below.trans levels.le) u hit

theorem apex_aim_escapes_of_outward {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K x y : ℝ} (wide : 1+p*q≤0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) (levels : H<K)
    (height : 0<y) (below : y<H) (insideP : p*y<x) (insideQ : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (leftExit : (0,0)∈(ms P).closedSegment →
      0≤q*y-x-reentryFactor q p*(x-p*y))
    (rightExit : (0,0)∈(ms Q).closedSegment →
      0≤x-p*y-reentryFactor p q*(q*y-x)) :
    EscapesWithReflectingTips ms ⟨(x,y),(-x,-y)⟩ := by
  exact apex_aim_escapes_of_outward_at_or_below wide left right near far levels
    height below.le insideP insideQ complete leftExit rightExit

/-- Four mirrors with perpendicular tilted supports and two
parallel horizontal mirrors admit an escaping launch from any source
strictly inside the wedge between its apex and the lower horizontal
level. The escape is the aim at the apex. The horizontal spans may
extend outside either support. -/
theorem perpendicular_apex_aim_escapes {n : ℕ} {ms : Fin n → Mirror}
    {P Q C D : Fin n} {p q H K x y : ℝ} (perpendicular : 1+p*q=0)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K) (levels : H<K)
    (height : 0<y) (below : y<H) (insideP : p*y<x) (insideQ : x<q*y)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D) :
    EscapesWithReflectingTips ms ⟨(x,y),(-x,-y)⟩ := by
  have zeroP : reentryFactor q p=0 := by simp [reentryFactor,mul_comm q p,perpendicular]
  have zeroQ : reentryFactor p q=0 := by simp [reentryFactor,perpendicular]
  apply apex_aim_escapes_of_outward perpendicular.le left right near far levels height below
    insideP insideQ complete
  · intro _
    rw [zeroP,zero_mul,sub_zero]
    exact sub_nonneg.mpr insideQ.le
  · intro _
    rw [zeroQ,zero_mul,sub_zero]
    exact sub_nonneg.mpr insideP.le

#print axioms outward_ray_escapes
#print axioms outward_apex_rebound_escapes
#print axioms perpendicular_outward_apex_rebound_escapes
#print axioms apex_aim_escapes_of_outward_at_or_below
#print axioms apex_aim_escapes_of_outward
#print axioms perpendicular_apex_aim_escapes

end OMA.S_mo_286155.ObtusePerpendicularApexEscape

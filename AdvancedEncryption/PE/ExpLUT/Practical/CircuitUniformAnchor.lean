import PE.ExpLUT.Practical.CircuitUniformGaussian

/-! Trapdoor, left block, negacyclic right block and lifting to the wide
publication modulus, on the assigned physical tape of FinitePE.setup. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.SetupNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib BlockSampler PreimageSampling Compact SigabaNeo.Lattices
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {p : Params} (H : FinitePE.Fits p)
abbrev small (p : Params) := 64*p.qPrimes.length
abbrev large (p : Params) := 128*p.qPrimes.length
abbrev Tapes (p : Params) := ExpLUTSaved.EncNet.Frame (FinitePE.setupBits p) 0
variable {D : Ctx (Tapes p)}

def start (p : Params) := p.mBar*p.tau*p.n*FinitePE.db
def step (p : Params) := p.qPrimes.length*p.n*FinitePE.ub
def count (p : Params) := p.mBar + 4*p.mB + 2 + 2*FinitePE.m p +
  2*FinitePE.helpers p + p.ell*FinitePE.m p + 4*companions p

theorem tapeCount (p : Params) : FinitePE.setupBits p = start p + count p*step p := by
  simp only [FinitePE.setupBits,start,count,step,Nat.mul_assoc]

def narrowCost (p : Params) := crtCost p.n p.qPrimes.length (small p)
def wideCost (p : Params) := crtCost p.n (p.qPrimes ++ p.pPrimes).length (large p)

include H

def narrow (h : Bus D (FinitePE.setupBits p) (fun t => t.1.val)) (i : ℕ) (hi : i < count p) :
    Build D (narrowCost p) (Vec p.n Z)
      (fun t => FinitePE.rns p.n p.q p.qPrimes t.1.val (start p+i*step p)) := by
  let : NeZero p.q := ⟨H.hq.ne'⟩
  apply crt H.qBits h
  rw [tapeCount, Nat.add_assoc]
  apply Nat.add_le_add_left
  exact (Nat.succ_mul i (step p)) ▸ Nat.mul_le_mul_right (step p) hi

def wide (h : Bus D (FinitePE.setupBits p) (fun t => t.1.val)) (i : ℕ) (hi : i+2 ≤ count p) :
    Build D (wideCost p) (Vec p.n Z) (fun t =>
      FinitePE.rns p.n p.Q (p.qPrimes ++ p.pPrimes) t.1.val (start p+i*step p)) := by
  let : NeZero p.Q := ⟨H.hQ.ne'⟩
  apply crt H.QBits h
  rw [tapeCount,Nat.add_assoc,List.length_append,H.alg.2.1.2.1]
  apply Nat.add_le_add_left
  simpa only [step,FinitePE.ub,Residue.ub,Nat.add_mul,two_mul] using
    Nat.mul_le_mul_right (step p) hi

def trapCost (p : Params) (f : CDT.Factors) :=
  rows p.mBar (rows p.tau (rows p.n (coeffCost ⟨p.sigmaT,f,none⟩ (small p))))

def trap (h : Bus D (FinitePE.setupBits p) (fun t => t.1.val)) (f : CDT.Factors) :
    Build D (trapCost p f) (Vec p.mBar (Vec p.tau (Vec p.n Z))) (fun t =>
      gather fun i => gather fun j =>
        FinitePE.noisePoly f p.n p.q p.sigmaT none t.1.val
          ((i.val*p.tau+j.val)*p.n*FinitePE.db)) := by
  let : NeZero p.q := ⟨H.hq.ne'⟩
  apply collect (sv _ (sv _ sz))
  intro i G e
  apply collect (sv _ sz)
  intro j K r
  apply noisePoly ⟨p.sigmaT,f,none⟩ H.qBits ((h.trans e).trans r)
  intro _
  have a := Nat.mul_le_mul_right p.tau i.isLt
  rw [Nat.succ_mul] at a
  have b := Nat.mul_le_mul_right CDT.db (Nat.mul_le_mul_right p.n
    (show i.val*p.tau+j.val+1 ≤ p.mBar*p.tau by omega))
  rw [Nat.succ_mul,Nat.add_mul] at b
  exact b.trans (Nat.le_add_right _ _)

def rightCost (p : Params) := p.mBar*(convCost p.n (small p)+addCost (small p))+
  (mulCost (small p)+addCost (small p))

variable {T : Tapes p → Trap p} {L : Tapes p → Left p}
def row (l : Left p) (t : Trap p) : Fin p.mB → R p :=
  Fin.addCases l (PreimageSampling.right ⟨l,t,0⟩)

def rowEntry (ht : Vec p.mBar (Vec p.tau (Vec p.n Z)) D T)
    (hl : Vec p.mBar (Vec p.n Z) D L) (j : Fin p.mB) (i : Fin p.n) :
    Σ K, Plan D K (rightCost p) ×' Z K (fun t => row (L t) (T t) j i) := by
  let : NeZero p.q := ⟨H.hq.ne'⟩
  induction j using Fin.addCases with
  | left j =>
    simp only [row,Fin.addCases_left]
    exact ⟨_,Plan.nil.weaken (Nat.zero_le _),hl j i⟩
  | right j =>
    simp only [row,Fin.addCases_right,PreimageSampling.right,Pi.sub_apply,Finset.sum_apply]
    obtain ⟨_,r,w⟩ := RingNet.sum H.qBits
      (G := D) (a := fun t s => negacyclicMul (L t s) (T t s j) i)
      (u := convCost p.n (small p)) (fun s _ e =>
        conv H.qBits (sv _ sz e (hl s)) (sv _ sz e (ht s j)) i)
    obtain ⟨_,u,y⟩ := minus H.qBits
      (zc (if i.val = 0 then (crtWeight p j : ZMod p.q) else 0)) w
    exact ⟨_,r.seq u,y⟩

def liftCost (p : Params) :=
  let k := large p
  let l := small p
  rightCost p + (k+1)*5 + divCost (k+1) k + (k+1)*modStep l +
    (mulCost l+addCost l) + l*modStep k + mulCost k + addCost k

def liftEntry (ht : Vec p.mBar (Vec p.tau (Vec p.n Z)) D T)
    (hl : Vec p.mBar (Vec p.n Z) D L) {A : Tapes p → Big p}
    (ha : Vec p.n Z D A) (j : Fin p.mB) (i : Fin p.n) :
    Σ K, Plan D K (liftCost p) ×' Z K (fun t => A t i +
      (p.p : ZMod p.Q) * ((row (L t) (T t) j i - down p (A t) i).val : ZMod p.Q)) := by
  let : NeZero p.q := ⟨H.hq.ne'⟩
  let : NeZero p.Q := ⟨H.hQ.ne'⟩
  have hp : 0 < p.p := Nat.pos_of_mul_pos_right H.hQ
  have le : p.p ≤ 2^large p := (Nat.le_mul_of_pos_right p.p H.hq).trans H.QBits
  have hhalf : Fits (fun _ : Tapes p => p.p/2) (large p) := fun _ => by dsimp; omega
  have hadd := (zfit (fun t => A t i) H.QBits).add hhalf
  obtain ⟨_,r,w⟩ := rowEntry H ht hl j i
  obtain ⟨_,s,x⟩ := Net.add ((ha i).up r) (wc _) hadd
  obtain ⟨_,d,v⟩ := quotient p.p hp le x hadd
  obtain ⟨_,a,b⟩ := RingNet.cast H.qBits v (n := large p+1)
    (fun t => (Nat.div_le_self _ _).trans_lt (hadd t))
  obtain ⟨_,c,o⟩ := minus H.qBits (w.up ((s.seq d).seq a)) b
  obtain ⟨_,e,y⟩ := RingNet.cast H.QBits o (zfit _ H.qBits)
  obtain ⟨_,f,z⟩ := times H.QBits (zc (p.p : ZMod p.Q)) y
  let all := (((((r.seq s).seq d).seq a).seq c).seq e).seq f
  obtain ⟨_,g,l⟩ := plus H.QBits ((ha i).up all) z
  exact ⟨_,all.seq g,l⟩

def anchorsCost (p : Params) := rows 2 (rows p.mB (wideCost p+p.n*liftCost p+1))
def anchors (h : Bus D (FinitePE.setupBits p) (fun t => t.1.val)) (ht : Vec p.mBar (Vec p.tau (Vec p.n Z)) D T)
    (hl : Vec p.mBar (Vec p.n Z) D L) :
    Build D (anchorsCost p) (Vec 2 (Vec p.mB (Vec p.n Z))) (fun t =>
      gather fun r => gather fun j => do
        let u ← FinitePE.rns p.n p.Q (p.qPrimes ++ p.pPrimes) t.1.val
          (start p+(p.mBar+2*(r.val*p.mB+j.val))*step p)
        return if r.val = 0 then fun i =>
          u i + (p.p : ZMod p.Q) * ((row (L t) (T t) j i - down p u i).val : ZMod p.Q) else u) := by
  apply collect (sv _ (sv _ sz))
  intro r G e
  apply collect (sv _ sz)
  intro j K g
  have hi : p.mBar+2*(r.val*p.mB+j.val)+2 ≤ count p := by
    have hh := Nat.mul_le_mul_right p.mB r.isLt
    rw [Nat.succ_mul] at hh
    unfold count
    omega
  apply Build.bind (wide H ((h.trans e).trans g) _ hi) (sv _ sz)
  intro M a y hy
  by_cases hr : r.val = 0
  · simp only [ite_eq_left hr]
    apply Build.purePlan
    apply vector sz
    intro i N b
    have en := ((e.trans g).trans a).trans b
    exact liftEntry H (sv _ (sv _ (sv _ sz)) en ht) (sv _ (sv _ sz) en hl)
      (sv _ sz b hy) j i
  · simp only [ite_eq_right hr]
    exact Build.ret hy

end
end ExpLUTSaved.Uniform.SetupNet

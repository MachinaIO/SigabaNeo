import VerifiedGate.Encoding

/-! The fixed-width, little-endian request and response protocol. -/
namespace VerifiedGate
open Lachesis Lachesis.Front

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

/-- Unsigned little-endian wire words. There is no padding on the pipe. -/
def bytes : Nat → Nat → List UInt8
  | 0,_ => []
  | k+1,x => UInt8.ofNat x :: bytes k (x / 256)

def number : List UInt8 → Nat
  | [] => 0
  | b::bs => b.toNat + 256 * number bs

theorem bytes_size (k x) : (bytes k x).length = k := by
  induction k generalizing x <;> simp [bytes, *]

theorem number_bytes (k x) (h : x < 256^k) : number (bytes k x) = x := by
  induction k generalizing x with
  | zero => simp [bytes,number]; simpa using (Nat.eq_zero_of_le_zero (by simpa using h : x ≤ 0)).symm
  | succ k ih =>
    have hx : x / 256 < 256^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact h.trans_eq (pow_succ _ _)
    rw [bytes,number,ih _ hx]
    change x % 256 + 256 * (x / 256) = x
    exact Nat.mod_add_div _ _

/-- The 64-bit device address is supplied by the driver at launch time.
All other kernel parameters are transmitted here. -/
def request (p : Packet) : ByteArray :=
  (bytes 4 p.acc ++ (bytes 4 p.sym ++ (bytes 4 p.cell ++
    (bytes 8 p.lower ++ bytes 8 p.upper)))).toByteArray

def unpackRequest (buf : ByteArray) : Packet :=
  let b := buf.data.toList
  let c := b.drop 4
  let d := c.drop 4
  let e := d.drop 4
  ⟨number (b.take 4),number (c.take 4),number (d.take 4),
    number (e.take 8),number (e.drop 8)⟩

theorem request_size (p : Packet) : (request p).data.toList.length = 28 := by
  simp [request,bytes_size]

theorem roundtrip {p : Packet} (h : p.Valid) : unpackRequest (request p) = p := by
  rcases h with ⟨ha,hx,hy,hl,hu⟩
  simp only [unpackRequest,request,List.toList_data_toByteArray,
    List.take_left' (bytes_size _ _), List.drop_left' (bytes_size _ _)]
  rw [number_bytes _ _ (by omega),number_bytes _ _ (by omega),
    number_bytes _ _ (by omega),number_bytes _ _ (by omega),number_bytes _ _ (by omega)]

def response (v : Nat) := (bytes 8 v).toByteArray

def unpackResponse (b : ByteArray) := number b.data.toList

theorem reply_ok {p : Packet} (h : p.Valid) :
    unpackResponse (response p.answer) = p.answer := by
  simp only [unpackResponse,response,List.toList_data_toByteArray]
  apply number_bytes
  rw [answer p h]
  exact (Nat.mod_lt _ (by decide : 0 < 64)).trans (by decide)

#print axioms roundtrip
#print axioms reply_ok

end VerifiedGate

import Cut
namespace Rank15
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
def cert3 : List Packet := [
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=2 then -1 else 0),(fun i => if i=8 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -1 else 0),(fun i => if i=8 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=2 then -1 else 0),(fun i => if i=4 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -1 else 0),(fun i => if i=4 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=3 then -1 else 0),(fun i => if i=0 then 1 else 0),(fun i => if i=12 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=2 then 2 else 0),(fun i => if i=3 then -2 else 0),(fun i => if i=0 then 1 else 0),(fun i => if i=8 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=1 then 2 else 0),(fun i => if i=3 then -2 else 0),(fun i => if i=0 then 1 else 0),(fun i => if i=8 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=2 then 2 else 0),(fun i => if i=3 then -2 else 0),(fun i => if i=0 then 1 else 0),(fun i => if i=4 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=1 then 2 else 0),(fun i => if i=3 then -2 else 0),(fun i => if i=0 then 1 else 0),(fun i => if i=4 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=1 then 1 else if i=2 then -1 else 0),(fun _ => 0),(fun i => if i=4 then 1 else if i=8 then 1 else 0),(fun _ => 0),80,false⟩,
  ⟨(fun i => if i=1 then 1 else if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=4 then 1 else if i=8 then -1 else 0),(fun _ => 0),80,false⟩,
  ⟨(fun i => if i=1 then 1 else if i=2 then -1 else 0),(fun _ => 0),(fun i => if i=4 then 1 else if i=8 then -1 else 0),(fun _ => 0),80,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=0 then 1 else 0),(fun _ => 0),340,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=0 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=0 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=4 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=3 then 1 else 0),(fun _ => 0),(fun i => if i=4 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=8 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=3 then 1 else 0),(fun _ => 0),(fun i => if i=8 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=12 then 1 else 0),(fun _ => 0),380,false⟩,
  ⟨(fun i => if i=2 then 1 else 0),(fun _ => 0),(fun i => if i=12 then 1 else 0),(fun _ => 0),380,false⟩,
  ⟨(fun i => if i=3 then 1 else 0),(fun _ => 0),(fun i => if i=12 then 1 else 0),(fun _ => 0),400,false⟩]
theorem cut3 : cutSep 3 K := by
  apply from_cert 3 cert3
  intro i j
  fin_cases i <;> fin_cases j <;> decide
end Rank15

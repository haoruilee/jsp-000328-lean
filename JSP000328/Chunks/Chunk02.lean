/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import JSP000328.SieveCore

set_option autoImplicit false

namespace JSP000328

/-- Packed 22-prime factorial remainder checkpoint at the start of chunk 02. -/
def cp02Start : ℕ := 1319821979082766637388430056406381213674547756460674267779836624755577119468592801448594009603185480633368
/-- Packed 22-prime factorial remainder checkpoint at the end of chunk 02. -/
def cp02End : ℕ := 482809073547584569173785939273021387859961760873345207768716521769230036269115405703080919911898898782501

theorem chunk_02_ok :
    checkChunk 4097 4097 6144 cp02Start cp02End = true := by
  decide +kernel

end JSP000328

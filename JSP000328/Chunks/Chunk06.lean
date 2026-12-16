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

/-- Packed 22-prime factorial remainder checkpoint at the start of chunk 06. -/
def cp06Start : ℕ := 1949604979196770090958602344147202486526393754294832184988187631693504154718636842628792455432214830262290
/-- Packed 22-prime factorial remainder checkpoint at the end of chunk 06. -/
def cp06End : ℕ := 478203084255495450935612933240297912986570059215596448599584403247760786651428219650737733325093542051107

theorem chunk_06_ok :
    checkChunk 12289 12289 14336 cp06Start cp06End = true := by
  decide +kernel

end JSP000328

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

/-- Packed 22-prime factorial remainder checkpoint at the start of chunk 04. -/
def cp04Start : ℕ := 8262154449569172078088073231169055718941696675330147055431687765159310548200257454354296815818776779536
/-- Packed 22-prime factorial remainder checkpoint at the end of chunk 04. -/
def cp04End : ℕ := 2841140107764617512357332368905474183006057495690434792383328392238452129830222446646169171224217472737624

theorem chunk_04_ok :
    checkChunk 8193 8193 10240 cp04Start cp04End = true := by
  decide +kernel

end JSP000328

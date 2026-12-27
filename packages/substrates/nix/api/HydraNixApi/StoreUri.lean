module

public import Std.Http.Data.URI

/-! Shared binary-cache store URI validation across `storage/store` and
`compute/worker` without dragging `Std.Http` into leaf `HydraNixApi` modules. -/

namespace Hydra.Store.Nix

private def validUriComponent (decoded : Option String) : Bool :=
  decoded.any fun value => value.all (fun c => c.toNat ≥ 32 && c.toNat != 127)

/-- A provisioned HTTP(S) or absolute file binary cache selector without
inline query parameters or fragments. -/
public def binaryCacheSelector (selector : String) : Bool := Id.run do
  let some uri := Std.Http.URI.parse? selector | return false
  let some authority := uri.authority | return false
  if uri.query.isSome || uri.fragment.isSome ||
      !uri.path.segments.all (fun part => validUriComponent part.decode) then return false
  if selector.startsWith "file:///" then return true
  unless selector.startsWith "https://" || selector.startsWith "http://" do return false
  if let some info := authority.userInfo then
    unless validUriComponent info.username.decode &&
        info.password.all (fun part => validUriComponent part.decode) do return false
  if let .empty := authority.host then return false
  return match authority.port with
    | .omitted => true
    | .value n => n > 0
    | .empty => false

end Hydra.Store.Nix

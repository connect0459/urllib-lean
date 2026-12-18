import Urllib.Url

namespace Urllib.Url

private def tail (url : Url) : String :=
  (url.query.map fun q => "?" ++ q).getD "" ++ (url.fragment.map fun f => "#" ++ f).getD ""

/-- With a host, the authority is `//`, the userinfo, and the host with the port. -/
theorem serialize_of_host (url : Url) (host : Host) (h : url.host = some host) :
    url.serialize = url.scheme ++ ":" ++ ("//" ++ serializeUserinfo url ++ serializeAuthorityHost url) ++
      serializePath url.path ++ tail url := by
  simp [serialize, tail, h, String.append_assoc]

/-- An opaque path follows the scheme directly when there is no host. -/
theorem serialize_of_opaque_path (url : Url) (text : String) (h : url.host = none)
    (hp : url.path = .opaque text) :
    url.serialize = url.scheme ++ ":" ++ text ++ tail url := by
  simp [serialize, tail, h, hp, serializePath, String.append_assoc]

end Urllib.Url

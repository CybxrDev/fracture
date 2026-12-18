# synthetic compile database: every ssl/ and crypto/ C file that belongs to the library
import json,pathlib,sys
for v in sys.argv[1:]:
  d=pathlib.Path(__file__).resolve().parent.parent/"work/build"/f"openssl-{v}"
  fl="-Iinclude -I. -Icrypto -DOPENSSL_THREADS -D_REENTRANT -DDSO_DLFCN -DHAVE_DLFCN_H -DL_ENDIAN".split()
  db=[]
  for f in sorted([*d.glob("ssl/*.c"),*d.glob("crypto/*.c"),*d.glob("crypto/*/*.c")]):
    if "int main(" in f.read_text(errors="replace"): continue
    r=str(f.relative_to(d)); db.append({"directory":str(d),"file":r,"arguments":["cc",*fl,"-I"+str(f.parent.relative_to(d)),"-c",r]})
  (d/"compile_commands.json").write_text(json.dumps(db)); print(v,len(db))

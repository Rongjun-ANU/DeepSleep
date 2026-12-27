"""Build local draft and social ZIPs or check an untouched draft extraction. Python 3.10+."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import argparse
import os
import posixpath
import re
import stat
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
SOCIAL = """
posters/DeepSleep-EN-feed.png posters/DeepSleep-EN-story.png posters/caption-EN.txt
posters/DeepSleep-ZH-feed.png posters/DeepSleep-ZH-story.png posters/caption-ZH.txt
""".split()
FILES = sorted(SOCIAL + """
CITATION.bib CITATION.cff README.md REFERENCES.md requirements.txt
posters/README.md posters/source/poster.html posters/source/render.cjs
posters/source/illustration.md posters/source/night-to-dawn.png
posters/print/DeepSleep-EN.pdf posters/print/DeepSleep-ZH.pdf
posters/print/DeepSleep-EN-600dpi.png posters/print/DeepSleep-ZH-600dpi.png
index.html index_CN.html web/guide.js web/model.js web/style.css web/theme.js
web/horizon.py web/horizon.gif web/poster.png web/horizon-dark.gif web/poster-dark.png
paper/DeepSleep.md paper/DeepSleep_CN.md paper/DeepSleep_CN.pdf paper/build_chinese.py
paper/phd_deep_sleep_law.pdf paper/phd_deep_sleep_law.tex paper/plot_phd_deep_sleep_law.py
paper/figures/fig0_deepsleep_S_x.pdf paper/figures/fig0_deepsleep_S_x.png
paper/figures/fig1_deep_sleep_and_phase.pdf paper/figures/fig1_deep_sleep_and_phase.png
paper/figures/fig2_extensions_phase_and_control.pdf paper/figures/fig2_extensions_phase_and_control.png
lean/README.md lean/lean-toolchain lean/lakefile.toml lean/lake-manifest.json
lean/DeepSleep.lean lean/Audit.lean
lean/DeepSleep/Core.lean lean/DeepSleep/Base.lean lean/DeepSleep/Output.lean
lean/DeepSleep/Static.lean lean/DeepSleep/Rolling.lean lean/DeepSleep/Skill.lean
lean/DeepSleep/Examples.lean lean/DeepSleep/ControlDefs.lean lean/DeepSleep/Paths.lean
lean/DeepSleep/ControlIntegrals.lean lean/DeepSleep/Training.lean lean/DeepSleep/Allocation.lean
lean/DeepSleep/Policy.lean lean/DeepSleep/Headline.lean lean/DeepSleep/Connections.lean
verification/README.md verification/lean.py verification/check.py verification/guide.cjs verification/package.py
""".split())
MANIFEST = 'SHA256SUMS'
FOLDER = 'DeepSleep/'
ARCHIVE = 'DeepSleep-working-draft.zip'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_paths():
    require(len(FILES) == len(set(name.casefold() for name in FILES)), "Duplicate entry")
    for name in FILES:
        require(re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_./-]*', name)
                and all(part and not part.startswith('.') for part in name.split('/')),
                f"Unsafe path {name}")


def read_tree(root):
    data = {}
    for name in FILES:
        path = root
        for part in name.split('/'):
            path = path / part
            require(not path.is_symlink(), f"Symlink {path}")
        require(path.is_file(), f"Missing file {name}")
        data[name] = path.read_bytes()
        require(data[name], f"Empty file {name}")
    return data


def check_links(data):
    count = 0
    for name, raw in data.items():
        if name.endswith('.md'):
            links = re.findall(r'\]\(([^)\s]+)\)', raw.decode())
        elif name.endswith('.html'):
            links = re.findall(r'(?:href|src)="([^"]+)"', raw.decode())
        elif name.endswith('.tex'):
            links = re.findall(r'\\includegraphics(?:\[[^]]*\])?\{([^}]+)\}', raw.decode())
        else:
            continue
        for link in links:
            url = urlsplit(link)
            if url.scheme in ('https', 'http'):
                continue
            require(not url.scheme and not url.netloc, f"Unexpected URI {link}")
            target = posixpath.normpath(posixpath.join(posixpath.dirname(name), url.path)) if url.path else name
            require(target in data, f"Broken link in {name} to {link}")
            if target.endswith('.html') and url.fragment:
                require(f'id="{url.fragment}"' in data[target].decode(), f"Missing anchor {link}")
            count += 1
    print(f"{count} relative links and figure references checked")


def contents(root):
    check_paths()
    data = read_tree(root)
    check_links(data)
    data[MANIFEST] = ''.join(f"{sha256(data[name]).hexdigest()}  {name}\n" for name in FILES).encode()
    return data


def verify_zip(archive, expected):
    with ZipFile(archive) as z:
        entries = z.infolist()
        require([e.filename for e in entries] == [FOLDER + n for n in expected],
                "Archive inventory mismatch, duplicate entry or unsafe path")
        for e in entries:
            name = e.filename[len(FOLDER):]
            require(stat.S_ISREG(e.external_attr >> 16), f"Non-regular member {name}")
            require(e.file_size == len(expected[name]) and z.read(e) == expected[name],
                    f"Content mismatch for {name}")


def verify_folder(root):
    # Check every path before any build can add unlisted files.
    expected = set(FILES) | {MANIFEST}
    paths = list(root.rglob('*'))
    require(all(not p.is_symlink() and (p.is_file() or p.is_dir()) for p in paths),
            "Non-regular path in extraction")
    found = {p.relative_to(root).as_posix() for p in paths if p.is_file()}
    require(expected == found, f"Unexpected or missing files {found ^ expected}")
    data = contents(root)
    require((root / MANIFEST).read_bytes() == data[MANIFEST], "Manifest or file digest mismatch")
    print(f"Verified {len(FILES)} files and {MANIFEST}")


def write_archive(archive, data):
    temporary = archive.with_suffix('.zip.part')
    with ZipFile(temporary, 'x') as z:
        for name, raw in data.items():
            member = ZipInfo(FOLDER + name, (1980, 1, 1, 0, 0, 0))
            member.create_system = 3
            member.external_attr = (stat.S_IFREG | 0o644) << 16
            z.writestr(member, raw, compress_type=ZIP_DEFLATED, compresslevel=9)
    verify_zip(temporary, data)
    os.replace(temporary, archive)
    digest = sha256(archive.read_bytes()).hexdigest()
    checksum = archive.with_suffix('.zip.sha256')
    require(not checksum.is_symlink(), "Refusing a symlinked checksum")
    checksum.write_bytes(f"{digest}  {archive.name}\n".encode())
    print(f"{len(data)} checked entries\n{digest}  {archive.name}")


def build():
    data = contents(ROOT)
    target = ROOT / 'dist'
    require(not target.is_symlink(), "Refusing a symlinked destination")
    target.mkdir(exist_ok=True)
    write_archive(target / ARCHIVE, data)
    social = {Path(name).name: data[name] for name in SOCIAL}
    require(len(social) == len(SOCIAL), "Duplicate social file name")
    write_archive(target / 'DeepSleep-social.zip', social)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['build', 'verify'])
    args = parser.parse_args()
    if args.action == 'build':
        build()
    else:
        verify_folder(ROOT)
